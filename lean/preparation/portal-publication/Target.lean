import Mathlib

-- Source (lem:array): the two array properties (eq:base) for an integer array B:
--   n ∣ k B(n,k)  and  B(pn,pk) ≡ B(n,k) (mod p^{v_p(n)+1}) for every prime p,
-- for all n ≥ 1, k ≥ 0.
def BaseProps (B : ℕ → ℕ → ℤ) : Prop :=
  ∀ n k : ℕ, 1 ≤ n →
    (n : ℤ) ∣ (k : ℤ) * B n k ∧
    ∀ p : ℕ, p.Prime → (p : ℤ) ^ (padicValNat p n + 1) ∣ B (p * n) (p * k) - B n k

-- Lemma (lem:array, coefficient arrays): for U ∈ ℤ[[z]] and B(n,k) = [z^k] U(z)^n,
-- the properties hold; in particular for binom(n,k) and binom(n+k-1,k).
def wishpool_target_prop : Prop :=
  (∀ U : PowerSeries ℤ, BaseProps (fun n k => PowerSeries.coeff k (U ^ n))) ∧
  BaseProps (fun n k => (Nat.choose n k : ℤ)) ∧
  BaseProps (fun n k => (Nat.choose (n + k - 1) k : ℤ))
