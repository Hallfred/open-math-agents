import OMAStatements.S_oeis_a037063

-- Reduction oeis-a037063.R1 of A037063: Smallest prime containing exactly n 5's.
-- Credit: @Hallfred
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a037063_R1

open OMA.S_oeis_a037063

/-! H1 produces a short prime; H2 tightens its upper bound to the structural threshold. -/
def H1 : Prop := ∀ n p : ℕ, 1 < n → IsLeastPrimeWithDigits 5 n p →
  ∃ q : ℕ, q.Prime ∧ countDigit 5 q = n ∧ q < 10 ^ (n + 2)

def H2 : Prop := ∀ n : ℕ, 1 < n →
  (∃ q : ℕ, q.Prime ∧ countDigit 5 q = n ∧ q < 10 ^ (n + 2)) →
  ∃ q : ℕ, q.Prime ∧ countDigit 5 q = n ∧ q < (10 ^ (n + 1) / 9) * 50 + 10

lemma cnt_zero : countDigit 5 0 = 0 := by simp [countDigit]

lemma cnt_step (m d : ℕ) (hd : d < 10) (hpos : 0 < 10 * m + d) :
    countDigit 5 (10 * m + d) = countDigit 5 m + (if d = 5 then 1 else 0) := by
  have h1 : (10 * m + d) % 10 = d := by omega
  have h2 : (10 * m + d) / 10 = m := by omega
  unfold countDigit
  rw [Nat.digits_def' (by norm_num) hpos, h1, h2, List.count_cons]
  simp

lemma cnt_split (m : ℕ) (hm : 0 < m) :
    countDigit 5 m = countDigit 5 (m / 10) + (if m % 10 = 5 then 1 else 0) := by
  have h := cnt_step (m / 10) (m % 10) (by omega) (by omega)
  have hm' : 10 * (m / 10) + m % 10 = m := by omega
  rw [hm'] at h
  exact h

lemma rep_succ (N : ℕ) : 10 ^ (N + 1) / 9 = 10 * (10 ^ N / 9) + 1 := by
  have h : 10 ^ N % 9 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  rw [pow_succ]
  omega

lemma rep_lt (N : ℕ) : 9 * (10 ^ N / 9) + 1 = 10 ^ N := by
  have h : 10 ^ N % 9 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  omega

lemma cnt_le : ∀ N m : ℕ, m < 10 ^ N → countDigit 5 m ≤ N := by
  intro N
  induction N with
  | zero =>
    intro m hm
    have : m = 0 := by simpa using hm
    rw [this, cnt_zero]
  | succ N ih =>
    intro m hm
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, cnt_zero]
      omega
    · rw [cnt_split m hpos]
      have h1 : m / 10 < 10 ^ N := by
        rw [pow_succ] at hm
        omega
      have := ih (m / 10) h1
      split_ifs <;> omega

/-- A number at most `55…5` (`N` fives) with `N` digits 5 is `55…5`. -/
lemma allFives : ∀ N m : ℕ, m ≤ 10 ^ N / 9 * 5 → countDigit 5 m = N →
    m = 10 ^ N / 9 * 5 := by
  intro N
  induction N with
  | zero =>
    intro m hm _
    norm_num at hm
    rw [hm]
    norm_num
  | succ N ih =>
    intro m hm hc
    have hrs := rep_succ N
    have hrl := rep_lt N
    rw [hrs] at hm ⊢
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, cnt_zero] at hc
      omega
    · rw [cnt_split m hpos] at hc
      have hle := cnt_le N (m / 10) (by omega)
      by_cases hd : m % 10 = 5
      · rw [if_pos hd] at hc
        have := ih (m / 10) (by omega) (by omega)
        omega
      · rw [if_neg hd] at hc
        omega

/-- A number at most `55…5` (`N+1` fives) with exactly `N` fives has one 5 lowered. -/
lemma shape : ∀ N m : ℕ, m ≤ 10 ^ (N + 1) / 9 * 5 → countDigit 5 m = N →
    ∃ j c : ℕ, j ≤ N ∧ c < 5 ∧ m + (5 - c) * 10 ^ j = 10 ^ (N + 1) / 9 * 5 := by
  intro N
  induction N with
  | zero =>
    intro m hm hc
    norm_num at hm
    have h5 : countDigit 5 5 = 1 := by
      have := cnt_step 0 5 (by norm_num) (by norm_num)
      simpa [cnt_zero] using this
    have hm5 : m ≠ 5 := by
      rintro rfl
      rw [h5] at hc
      omega
    have hg : 10 ^ (0 + 1) / 9 * 5 = 5 := by norm_num
    refine ⟨0, m, le_refl _, by omega, ?_⟩
    show m + (5 - m) * 10 ^ 0 = 10 ^ (0 + 1) / 9 * 5
    rw [hg, pow_zero]
    omega
  | succ N ih =>
    intro m hm hc
    have hrs := rep_succ (N + 1)
    rw [hrs] at hm ⊢
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, cnt_zero] at hc
      omega
    · rw [cnt_split m hpos] at hc
      by_cases hd : m % 10 = 5
      · rw [if_pos hd] at hc
        obtain ⟨j, c, hj, hc5, he⟩ := ih (m / 10) (by omega) (by omega)
        refine ⟨j + 1, c, by omega, hc5, ?_⟩
        have hp : (5 - c) * 10 ^ (j + 1) = 10 * ((5 - c) * 10 ^ j) := by
          rw [pow_succ]
          ring
        rw [hp]
        omega
      · rw [if_neg hd] at hc
        have := allFives (N + 1) (m / 10) (by omega) (by omega)
        refine ⟨0, m % 10, by omega, by omega, ?_⟩
        rw [pow_zero]
        omega

lemma core (n p : ℕ) (hn : 1 < n) (hl : IsLeastPrimeWithDigits 5 n p)
    (hq : ∃ q : ℕ, q.Prime ∧ countDigit 5 q = n ∧ q ≤ (10 ^ (n + 1) / 9) * 50 + 9) :
    ∃ b k c : ℕ, 1 ≤ b ∧ b ≤ 9 ∧ 1 ≤ k ∧ k ≤ n + 1 ∧ c < 5 ∧
      p + (5 - c) * 10 ^ k = (10 ^ (n + 1) / 9) * 50 + b := by
  obtain ⟨hp, hc, hmin⟩ := hl
  obtain ⟨q, hqp, hqc, hqle⟩ := hq
  have hpq : p ≤ q := by
    by_contra hlt
    exact hmin q (by omega) hqp hqc
  have hpne2 : p ≠ 2 := by
    intro he
    subst p
    norm_num [countDigit] at hc
    omega
  have hpne5 : p ≠ 5 := by
    intro he
    subst p
    norm_num [countDigit] at hc
    omega
  have hd0 : p % 10 ≠ 0 := by
    intro h
    have hdiv : 2 ∣ p := by omega
    rcases (Nat.dvd_prime hp).1 hdiv with h1 | h1 <;> omega
  have hd5 : p % 10 ≠ 5 := by
    intro h
    have hdiv : 5 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    rcases (Nat.dvd_prime hp).1 hdiv with h1 | h1
    · norm_num at h1
    · exact hpne5 h1.symm
  have hpos : 0 < p := hp.pos
  rw [cnt_split p hpos, if_neg hd5] at hc
  obtain ⟨j, c, hj, hc5, he⟩ := shape n (p / 10) (by omega) (by omega)
  refine ⟨p % 10, j + 1, c, by omega, by omega, by omega, by omega, hc5, ?_⟩
  have hpw : (5 - c) * 10 ^ (j + 1) = 10 * ((5 - c) * 10 ^ j) := by
    rw [pow_succ]
    ring
  rw [hpw]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a037063.main := by
  intro h1 h2 n p hn hl
  obtain ⟨q, hqp, hqc, hqle⟩ := h2 n hn (h1 n p hn hl)
  have hqbound : q ≤ (10 ^ (n + 1) / 9) * 50 + 9 := by omega
  exact core n p hn hl ⟨q, hqp, hqc, hqbound⟩

end OMA.R_oeis_a037063_R1
