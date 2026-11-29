import OMAStatements.S_oeis_a037063

-- Reduction oeis-a037063.R1 of A037063: Smallest prime containing exactly n 5's.
-- Credit: @Hallfred
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a037063_R1

open OMA.S_oeis_a037063

def H1 : Prop :=
  ∀ n p : ℕ, 1 < n → countDigit 5 p = n →
    p ≤ (10 ^ (n + 1) / 9) * 50 + 9 →
    ∃ b k c : ℕ, 1 ≤ b ∧ b ≤ 9 ∧ 1 ≤ k ∧ k ≤ n + 1 ∧ c < 5 ∧
      p + (5 - c) * 10 ^ k = (10 ^ (n + 1) / 9) * 50 + b

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ∃ q : ℕ, Nat.Prime q ∧ countDigit 5 q = n ∧
    q ≤ (10 ^ (n + 1) / 9) * 50 + 9

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a037063.main := by
  intro digits primeBound n p hn hp
  obtain ⟨q, hqPrime, hqCount, hqBound⟩ := primeBound n hn
  have hpLe : p ≤ q := by
    by_contra h
    have hqp : q < p := by omega
    exact hp.2.2 q hqp hqPrime hqCount
  exact digits n p hn hp.2.1 (hpLe.trans hqBound)

end OMA.R_oeis_a037063_R1
