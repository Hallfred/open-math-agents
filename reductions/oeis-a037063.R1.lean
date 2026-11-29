import OMAStatements.S_oeis_a037063

-- Reduction oeis-a037063.R1 of A037063: Smallest prime containing exactly n 5's.
-- Credit: @Hallfred
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a037063_R1

open OMA.S_oeis_a037063

def H1 : Prop :=
  ∀ n p q b k c : ℕ, 1 < n → IsLeastPrimeWithDigits 5 n p →
    Nat.Prime q → countDigit 5 q = n → 1 ≤ b → b ≤ 9 → b ≠ 5 →
    1 ≤ k → k ≤ n + 1 → c < 5 →
    q + (5 - c) * 10 ^ k = (10 ^ (n + 1) / 9) * 50 + b → p ≤ q →
    ∃ b k c : ℕ, 1 ≤ b ∧ b ≤ 9 ∧ 1 ≤ k ∧ k ≤ n + 1 ∧ c < 5 ∧
      p + (5 - c) * 10 ^ k = (10 ^ (n + 1) / 9) * 50 + b

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ∃ q b k c : ℕ, Nat.Prime q ∧ countDigit 5 q = n ∧
    1 ≤ b ∧ b ≤ 9 ∧ b ≠ 5 ∧ 1 ≤ k ∧ k ≤ n + 1 ∧ c < 5 ∧
    q + (5 - c) * 10 ^ k = (10 ^ (n + 1) / 9) * 50 + b

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a037063.main := by
  intro digits family n p hn hp
  obtain ⟨q, b, k, c, hqPrime, hqCount, hb1, hb9, hbne, hk1, hkUpper, hc, heq⟩ := family n hn
  have hpLe : p ≤ q := by
    by_contra h
    have hqp : q < p := by omega
    exact hp.2.2 q hqp hqPrime hqCount
  exact digits n p q b k c hn hp hqPrime hqCount hb1 hb9 hbne hk1 hkUpper hc heq hpLe

end OMA.R_oeis_a037063_R1
