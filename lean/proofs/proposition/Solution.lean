import Target

-- Helper: divisibility by a scalar power series gives divisibility of every coefficient.
theorem wp_coeff_dvd_of_dvd (c : ℤ) (f : PowerSeries ℤ) (h : PowerSeries.C c ∣ f) (i : ℕ) :
    c ∣ PowerSeries.coeff i f := by
  obtain ⟨g, rfl⟩ := h
  rw [PowerSeries.coeff_C_mul]
  exact Dvd.intro _ rfl

-- Helper: if p divides every coefficient, then p divides the series.
theorem wp_dvd_of_coeff_dvd (p : ℕ) (f : PowerSeries ℤ)
    (h : ∀ i, (p : ℤ) ∣ PowerSeries.coeff i f) : (p : PowerSeries ℤ) ∣ f := by
  refine ⟨PowerSeries.mk (fun i => PowerSeries.coeff i f / (p : ℤ)), ?_⟩
  ext i
  rw [show (p : PowerSeries ℤ) = PowerSeries.C (p : ℤ) from (map_natCast _ p).symm,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, Int.mul_ediv_cancel' (h i)]

-- Frobenius: W^p is congruent to W(z^p) modulo p.
theorem wp_frob (p : ℕ) (hp : p.Prime) (W : PowerSeries ℤ) :
    (p : PowerSeries ℤ) ∣ W ^ p - PowerSeries.expand p hp.ne_zero W := by
  have := Fact.mk hp
  apply wp_dvd_of_coeff_dvd
  intro i
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hfr := PowerSeries.map_frobenius_expand (R := ZMod p) p hp.ne_zero
    (f := PowerSeries.map (Int.castRingHom (ZMod p)) W)
  simp only [ZMod.frobenius_zmod, PowerSeries.map_id, id_eq] at hfr
  have key : PowerSeries.map (Int.castRingHom (ZMod p))
      (W ^ p - PowerSeries.expand p hp.ne_zero W) = 0 := by
    rw [map_sub, map_pow, PowerSeries.map_expand, hfr, sub_self]
  have hc := congrArg (PowerSeries.coeff i) key
  rw [PowerSeries.coeff_map, map_zero] at hc
  simpa using hc

-- The prime-scaling congruence for coefficient arrays.
theorem wp_cong (p : ℕ) (hp : p.Prime) (U : PowerSeries ℤ) (v m k : ℕ) :
    (p : ℤ) ^ (v + 1) ∣ PowerSeries.coeff (p * k) (U ^ (p * (p ^ v * m))) -
      PowerSeries.coeff k (U ^ (p ^ v * m)) := by
  have h1 := dvd_sub_pow_of_dvd_sub (wp_frob p hp (U ^ m)) v
  rw [← map_pow] at h1
  have e1 : U ^ (p * (p ^ v * m)) = ((U ^ m) ^ p) ^ (p ^ v) := by
    rw [← pow_mul, ← pow_mul]
    ring_nf
  have e2 : U ^ (p ^ v * m) = (U ^ m) ^ (p ^ v) := by
    rw [← pow_mul, mul_comm]
  rw [e1, e2, ← PowerSeries.coeff_expand_mul p hp.ne_zero ((U ^ m) ^ (p ^ v)) k, ← map_sub]
  apply wp_coeff_dvd_of_dvd
  rw [map_pow, map_natCast]
  exact h1

-- The divisibility n ∣ k B(n,k) from the derivative of U^n.
theorem wp_div (U : PowerSeries ℤ) (n k : ℕ) :
    (n : ℤ) ∣ (k : ℤ) * PowerSeries.coeff k (U ^ n) := by
  cases k with
  | zero => simp
  | succ j =>
    have h := PowerSeries.coeff_derivative (U ^ n) j
    rw [PowerSeries.derivative_pow, mul_assoc,
      show ((n : ℕ) : PowerSeries ℤ) = PowerSeries.C (n : ℤ) from (map_natCast _ n).symm,
      PowerSeries.coeff_C_mul] at h
    push_cast
    rw [mul_comm, ← h]
    exact Dvd.intro _ rfl

-- Transfer of the properties along agreement for n ≥ 1.
theorem wp_base_of_eq (B B' : ℕ → ℕ → ℤ) (h : ∀ n k, 1 ≤ n → B n k = B' n k)
    (hB' : BaseProps B') : BaseProps B := by
  intro n k hn
  obtain ⟨h1, h2⟩ := hB' n k hn
  refine ⟨by rw [h n k hn]; exact h1, fun p hp => ?_⟩
  rw [h n k hn, h (p * n) (p * k) (Nat.mul_pos hp.pos hn)]
  exact h2 p hp

theorem wp_general (U : PowerSeries ℤ) :
    BaseProps (fun n k => PowerSeries.coeff k (U ^ n)) := by
  intro n k _
  refine ⟨wp_div U n k, fun p hp => ?_⟩
  obtain ⟨m, hm⟩ := pow_padicValNat_dvd (p := p) (n := n)
  generalize padicValNat p n = v at hm ⊢
  subst hm
  exact wp_cong p hp U v m k

theorem wp_choose : BaseProps (fun n k => (Nat.choose n k : ℤ)) := by
  apply wp_base_of_eq _ _ _ (wp_general ((Polynomial.X + 1 : Polynomial ℤ) : PowerSeries ℤ))
  intro n k _
  rw [← Polynomial.coe_pow, Polynomial.coeff_coe, Polynomial.coeff_X_add_one_pow]

theorem wp_neg_choose : BaseProps (fun n k => (Nat.choose (n + k - 1) k : ℤ)) := by
  apply wp_base_of_eq _ _ _ (wp_general (PowerSeries.mk 1))
  intro n k hn
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  rw [PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk,
    show d + 1 + k - 1 = d + k by omega, Nat.choose_symm_add]

theorem wishpool_solution : wishpool_target_prop :=
  ⟨wp_general, wp_choose, wp_neg_choose⟩
