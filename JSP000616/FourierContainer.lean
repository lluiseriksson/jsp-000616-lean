import JSP000616.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Bertrand

open Filter Real Finset Complex
open scoped BigOperators

namespace JSP000616

/-! ### Section 3 of Green (2004): Finite Fourier Analysis on `ZMod p` and Container Family `ℱ` -/

section ZModFourier

/-- Additive character `e_p(x) = exp(2π i x.val / p)` on `ZMod p`. -/
noncomputable def ep (p : ℕ) (x : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ))

lemma ep_zero (p : ℕ) [NeZero p] : ep p 0 = 1 := by
  simp [ep]

lemma ep_add (p : ℕ) [NeZero p] (x y : ZMod p) : ep p (x + y) = ep p x * ep p y := by
  unfold ep
  rw [← Complex.exp_add]
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hval : ((x + y).val : ℕ) = (x.val + y.val) % p := ZMod.val_add x y
  have hdiv : (x.val + y.val : ℕ) = (x.val + y.val) % p + p * ((x.val + y.val) / p) := by
    have := (Nat.div_add_mod (x.val + y.val) p).symm
    omega
  set q : ℕ := (x.val + y.val) / p
  have hdiff : 2 * ↑Real.pi * I * ↑(x + y).val / ↑p =
      (2 * ↑Real.pi * I * ↑x.val / ↑p + 2 * ↑Real.pi * I * ↑y.val / ↑p) +
      ((-(q : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * I) := by
    have hcast : (((x + y).val : ℕ) : ℂ) = (x.val : ℂ) + (y.val : ℂ) - (p : ℂ) * (q : ℂ) := by
      rw [hval]
      have h1 : ((x.val + y.val : ℕ) : ℂ) = (((x.val + y.val) % p : ℕ) : ℂ) + (p : ℂ) * (q : ℂ) := by
        exact_mod_cast hdiv
      push_cast at h1
      linear_combination -h1
    rw [hcast]
    field_simp [hp]
    push_cast
    ring
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma ep_natCast (p : ℕ) [NeZero p] (n : ℕ) :
    ep p (n : ZMod p) = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (p : ℂ)) := by
  unfold ep
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hval : ((n : ZMod p).val : ℕ) = n % p := by simp [ZMod.val_natCast]
  have hdiv : n = n % p + p * (n / p) := by
    have := (Nat.div_add_mod n p).symm; omega
  set q : ℕ := n / p
  have hdiff : 2 * ↑Real.pi * I * ↑((n : ZMod p).val) / ↑p =
      2 * ↑Real.pi * I * ↑n / ↑p + ((-(q : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * I) := by
    have hcast : (((n : ZMod p).val : ℕ) : ℂ) = (n : ℂ) - (p : ℂ) * (q : ℂ) := by
      rw [hval]
      have h1 : (n : ℂ) = ((n % p : ℕ) : ℂ) + (p : ℂ) * (q : ℂ) := by exact_mod_cast hdiv
      linear_combination -h1
    rw [hcast]
    field_simp [hp]
    push_cast
    ring
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma ep_intCast (p : ℕ) [NeZero p] (n : ℤ) :
    ep p (n : ZMod p) = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (p : ℂ)) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have h1 : ep p (n : ZMod p) * ep p ((-n : ℤ) : ZMod p) = 1 := by
    rw [← ep_add, ← Int.cast_add, add_neg_cancel, Int.cast_zero, ep_zero]
  cases n with
  | ofNat k =>
    simpa using ep_natCast p k
  | negSucc k =>
    have hpos : ep p ((k + 1 : ℕ) : ZMod p) =
        Complex.exp (2 * Real.pi * Complex.I * ((k + 1 : ℕ) : ℂ) / (p : ℂ)) := ep_natCast p (k + 1)
    have hneg : (Int.negSucc k : ZMod p) = -((k + 1 : ℕ) : ZMod p) := by simp [Int.negSucc_eq]
    have hprod : ep p (Int.negSucc k : ZMod p) * ep p ((k + 1 : ℕ) : ZMod p) = 1 := by
      rw [hneg, ← ep_add, neg_add_cancel, ep_zero]
    rw [hpos] at hprod
    have hinv : ep p (Int.negSucc k : ZMod p) =
        (Complex.exp (2 * Real.pi * Complex.I * ((k + 1 : ℕ) : ℂ) / (p : ℂ)))⁻¹ :=
      eq_inv_of_mul_eq_one_left hprod
    rw [hinv, ← Complex.exp_neg]
    congr 1
    simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
    ring

lemma ep_neg (p : ℕ) [NeZero p] (x : ZMod p) : ep p (-x) = starRingEnd ℂ (ep p x) := by
  have hprod : ep p (-x) * ep p x = 1 := by rw [← ep_add, neg_add_cancel, ep_zero]
  unfold ep
  rw [← Complex.exp_conj]
  have hconj : starRingEnd ℂ (2 * ↑Real.pi * I * ↑x.val / ↑p) =
      -(2 * ↑Real.pi * I * ↑x.val / ↑p) := by
    simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hconj, Complex.exp_neg]
  exact eq_inv_of_mul_eq_one_left hprod

lemma norm_ep (p : ℕ) (x : ZMod p) : ‖ep p x‖ = 1 := by
  unfold ep
  have harg : 2 * ↑Real.pi * I * ↑x.val / ↑p = ((2 * Real.pi * (x.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

lemma ep_ne_one_of_ne_zero {p : ℕ} [NeZero p] {r : ZMod p} (hr : r ≠ 0) : ep p r ≠ 1 := by
  unfold ep
  intro heq
  rw [Complex.exp_eq_one_iff] at heq
  rcases heq with ⟨n, hn⟩
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h1 : (r.val : ℂ) / (p : ℂ) = (n : ℂ) := by
    apply mul_left_cancel₀ h2piI
    calc 2 * ↑Real.pi * I * (↑r.val / ↑p)
        = 2 * ↑Real.pi * I * ↑r.val / ↑p := by ring
      _ = ↑n * (2 * ↑Real.pi * I) := hn
      _ = 2 * ↑Real.pi * I * ↑n := by ring
  have h2 : (r.val : ℂ) = (n : ℂ) * (p : ℂ) := by
    rw [div_eq_iff hp] at h1; exact h1
  have h3 : (r.val : ℤ) = n * (p : ℤ) := by exact_mod_cast h2
  have hrpos : 0 < r.val := Nat.pos_of_ne_zero fun h ↦ hr (by rw [← ZMod.natCast_zmod_val r, h, Nat.cast_zero])
  have hrlt : r.val < p := ZMod.val_lt r
  have hlt1 : (0 : ℤ) < n * (p : ℤ) := by omega
  have hlt2 : n * (p : ℤ) < (p : ℤ) := by omega
  have hnge1 : 1 ≤ n := by nlinarith
  nlinarith

/-- Orthogonality of characters on `ZMod p`. -/
lemma sum_ep (p : ℕ) [NeZero p] (r : ZMod p) :
    ∑ x : ZMod p, ep p (r * x) = if r = 0 then (p : ℂ) else 0 := by
  split_ifs with hr
  · subst hr
    simp [ep_zero, ZMod.card]
  · have hshift : ep p r * ∑ x : ZMod p, ep p (r * x) = ∑ x : ZMod p, ep p (r * x) := by
      rw [Finset.mul_sum]
      have h1 : ∀ x : ZMod p, ep p r * ep p (r * x) = ep p (r * (x + 1)) := by
        intro x; rw [mul_add, mul_one, add_comm, ep_add]
      simp_rw [h1]
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ (fun _ ↦ rfl)
    have hne : ep p r - 1 ≠ 0 := sub_ne_zero.mpr (ep_ne_one_of_ne_zero hr)
    have hmul : (ep p r - 1) * ∑ x : ZMod p, ep p (r * x) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left hne

/-- Discrete Fourier transform on `ZMod p`. -/
noncomputable def fhat {p : ℕ} [NeZero p] (f : ZMod p → ℂ) (r : ZMod p) : ℂ :=
  ∑ x : ZMod p, f x * ep p (r * x)

/-- Convolution on `ZMod p`. -/
noncomputable def zconv {p : ℕ} [NeZero p] (f g : ZMod p → ℂ) (x : ZMod p) : ℂ :=
  ∑ y : ZMod p, f y * g (x - y)

/-- Indicator function of a finset `A ⊆ ZMod p` valued in `ℂ`. -/
noncomputable def zind {p : ℕ} (A : Finset (ZMod p)) (x : ZMod p) : ℂ :=
  if x ∈ A then 1 else 0

lemma fhat_zconv {p : ℕ} [NeZero p] (f g : ZMod p → ℂ) (r : ZMod p) :
    fhat (zconv f g) r = fhat f r * fhat g r := by
  unfold fhat zconv
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.mul_sum]
  have h1 : ∀ x : ZMod p, f y * g (x - y) * ep p (r * x) =
      f y * ep p (r * y) * (g (x - y) * ep p (r * (x - y))) := by
    intro x
    have : ep p (r * x) = ep p (r * y) * ep p (r * (x - y)) := by
      rw [← ep_add, ← mul_add, add_sub_cancel]
    rw [this]; ring
  simp_rw [h1]
  exact Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ ↦ rfl)

/-- Parseval's identity on `ZMod p`. -/
lemma parseval_zmod {p : ℕ} [NeZero p] (f : ZMod p → ℂ) :
    ∑ x : ZMod p, ‖f x‖ ^ 2 = (p : ℝ)⁻¹ * ∑ r : ZMod p, ‖fhat f r‖ ^ 2 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  suffices hC : ((∑ r : ZMod p, ‖fhat f r‖ ^ 2 : ℝ) : ℂ) =
      (p : ℂ) * ((∑ x : ZMod p, ‖f x‖ ^ 2 : ℝ) : ℂ) by
    have hR : ∑ r : ZMod p, ‖fhat f r‖ ^ 2 = (p : ℝ) * ∑ x : ZMod p, ‖f x‖ ^ 2 := by
      exact_mod_cast hC
    rw [hR, inv_mul_cancel_left₀ hp0]
  have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  simp_rw [Complex.ofReal_sum, hnorm_sq]
  unfold fhat
  have hstep : ∑ r : ZMod p, (∑ x : ZMod p, f x * ep p (r * x)) *
      starRingEnd ℂ (∑ y : ZMod p, f y * ep p (r * y)) =
      ∑ x : ZMod p, ∑ y : ZMod p, f x * starRingEnd ℂ (f y) *
        ∑ r : ZMod p, ep p ((x - y) * r) := by
    simp_rw [map_sum, map_mul, ← ep_neg, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hep : ep p (r * x) * ep p (-(r * y)) = ep p ((x - y) * r) := by
      rw [← ep_add]; congr 1; ring
    calc f x * ep p (r * x) * (starRingEnd ℂ (f y) * ep p (-(r * y)))
        = f x * starRingEnd ℂ (f y) * (ep p (r * x) * ep p (-(r * y))) := by ring
      _ = f x * starRingEnd ℂ (f y) * ep p ((x - y) * r) := by rw [hep]
  rw [hstep]
  simp_rw [sum_ep]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hinner : ∑ y : ZMod p, f x * starRingEnd ℂ (f y) * (if x - y = 0 then (p : ℂ) else 0) =
      (p : ℂ) * (f x * starRingEnd ℂ (f x)) := by
    rw [Finset.sum_eq_single x]
    · simp [mul_comm]
    · intro y _ hy
      have : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
      simp [this]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  exact hinner

lemma fhat_zind_zero {p : ℕ} [NeZero p] (A : Finset (ZMod p)) :
    fhat (zind A) 0 = (A.card : ℂ) := by
  simp [fhat, zind, ep_zero]

lemma parseval_zind {p : ℕ} [NeZero p] (A : Finset (ZMod p)) :
    ∑ r : ZMod p, ‖fhat (zind A) r‖ ^ 2 = (A.card : ℝ) * (p : ℝ) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have h1 := parseval_zmod (zind A)
  have h2 : ∑ x : ZMod p, ‖zind A x‖ ^ 2 = (A.card : ℝ) := by
    have : ∀ x : ZMod p, ‖zind A x‖ ^ 2 = if x ∈ A then (1 : ℝ) else 0 := by
      intro x; unfold zind; split_ifs <;> simp
    simp_rw [this]
    simp
  rw [h2] at h1
  field_simp [hp0] at h1
  linarith

end ZModFourier

/-! ### Distance to nearest integer and the symmetric progression kernel `g` -/

/-- Distance from a real number `t` to the nearest integer. -/
noncomputable def distToInt (t : ℝ) : ℝ :=
  |t - (round t : ℝ)|

lemma distToInt_nonneg (t : ℝ) : 0 ≤ distToInt t := abs_nonneg _

lemma distToInt_le_abs_sub_int (t : ℝ) (k : ℤ) : distToInt t ≤ |t - (k : ℝ)| := by
  unfold distToInt
  have h1 := abs_sub_round t
  -- `|t - round t| ≤ 1/2`, and for any `k : ℤ`, either `k = round t` or `|k - round t| ≥ 1`
  by_cases hk : k = round t
  · subst hk; exact le_rfl
  · have hdiff : (1 : ℝ) ≤ |(k : ℝ) - (round t : ℝ)| := by
      have : (1 : ℤ) ≤ |k - round t| := Int.one_le_abs (sub_ne_zero.mpr hk)
      exact_mod_cast this
    have htri : |(k : ℝ) - (round t : ℝ)| ≤ |t - (k : ℝ)| + |t - (round t : ℝ)| := by
      have : (k : ℝ) - (round t : ℝ) = (t - (round t : ℝ)) - (t - (k : ℝ)) := by ring
      rw [this]
      calc |(t - (round t : ℝ)) - (t - (k : ℝ))|
          ≤ |t - (round t : ℝ)| + |t - (k : ℝ)| := abs_sub _ _
        _ = |t - (k : ℝ)| + |t - (round t : ℝ)| := add_comm _ _
    linarith

lemma distToInt_nat_mul_le (j : ℕ) (t : ℝ) : distToInt ((j : ℝ) * t) ≤ (j : ℝ) * distToInt t := by
  calc distToInt ((j : ℝ) * t)
      ≤ |(j : ℝ) * t - (((j : ℤ) * round t : ℤ) : ℝ)| := distToInt_le_abs_sub_int _ _
    _ = |(j : ℝ) * (t - (round t : ℝ))| := by push_cast; ring_nf
    _ = (j : ℝ) * |t - (round t : ℝ)| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
    _ = (j : ℝ) * distToInt t := rfl

lemma one_sub_cos_two_pi_mul_le (t : ℝ) :
    1 - Real.cos (2 * Real.pi * t) ≤ 2 * Real.pi ^ 2 * distToInt t ^ 2 := by
  have htrig : 1 - Real.cos (2 * Real.pi * t) = 2 * Real.sin (Real.pi * t) ^ 2 := by
    have := Real.cos_two_mul (Real.pi * t)
    have h2 : 2 * (Real.pi * t) = 2 * Real.pi * t := by ring
    rw [h2] at this
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * t)
    linarith
  rw [htrig]
  set k := round t
  have hsin_eq : |Real.sin (Real.pi * t)| = |Real.sin (Real.pi * (t - (k : ℝ)))| := by
    have harg : Real.pi * t = Real.pi * (t - (k : ℝ)) + (k : ℤ) * Real.pi := by ring
    rw [harg, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hsin_le : |Real.sin (Real.pi * t)| ≤ Real.pi * distToInt t := by
    rw [hsin_eq]
    calc |Real.sin (Real.pi * (t - (k : ℝ)))|
        ≤ |Real.pi * (t - (k : ℝ))| := Real.abs_sin_le_abs
      _ = Real.pi * |t - (k : ℝ)| := by rw [abs_mul, abs_of_pos Real.pi_pos]
      _ = Real.pi * distToInt t := rfl
  have hsq : Real.sin (Real.pi * t) ^ 2 ≤ (Real.pi * distToInt t) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
  nlinarith

/-- Symmetric progression `P = {j * d | -(L-1) ≤ j ≤ L-1} ⊆ ZMod p`. -/
def symProg (p L : ℕ) (d : ZMod p) : Finset (ZMod p) :=
  (Finset.Icc (-(L - 1 : ℤ)) (L - 1 : ℤ)).image (fun j : ℤ ↦ (j : ZMod p) * d)

lemma symProg_card {p L : ℕ} [Fact p.Prime] (hL1 : 1 ≤ L) (hLp : 2 * L - 1 < p)
    {d : ZMod p} (hd : d ≠ 0) :
    (symProg p L d).card = 2 * L - 1 := by
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  unfold symProg
  rw [Finset.card_image_of_injOn]
  · rw [Int.card_Icc]; omega
  · intro j₁ hj₁ j₂ hj₂ hEq
    dsimp only at hEq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
    have hmul : ((j₁ : ZMod p) - (j₂ : ZMod p)) * d = 0 := by
      rw [sub_mul, hEq, sub_self]
    have hsub0 : ((j₁ - j₂ : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_sub]; exact (mul_eq_zero.mp hmul).resolve_right hd
    have hdvd : (p : ℤ) ∣ j₁ - j₂ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hsub0
    rcases hdvd with ⟨k, hk⟩
    have hp_gt : 2 * (L : ℤ) - 1 < (p : ℤ) := by omega
    have hk0 : k = 0 := by nlinarith
    subst hk0
    omega

/-- Real-valued Fourier multiplier `g_val(r)` of the normalized symmetric progression `P`. -/
noncomputable def gVal (p L : ℕ) (d r : ZMod p) : ℝ :=
  ((2 * L - 1 : ℝ)⁻¹) *
    (1 + 2 * ∑ j ∈ Finset.Icc 1 (L - 1), Real.cos (2 * Real.pi * (j : ℝ) * (((r * d).val : ℝ) / (p : ℝ))))

lemma fhat_symProg {p L : ℕ} [Fact p.Prime] (hL1 : 1 ≤ L) (hLp : 2 * L - 1 < p)
    {d : ZMod p} (hd : d ≠ 0) (r : ZMod p) :
    fhat (zind (symProg p L d)) r = ((2 * L - 1 : ℕ) : ℂ) * (gVal p L d r : ℂ) := by
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have h2L0 : (2 * (L : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    linarith
  have hsum_zind : fhat (zind (symProg p L d)) r = ∑ x ∈ symProg p L d, ep p (r * x) := by
    unfold fhat
    have h1 : ∀ x : ZMod p, zind (symProg p L d) x * ep p (r * x) =
        if x ∈ symProg p L d then ep p (r * x) else 0 := fun x ↦ by
      unfold zind; split_ifs <;> simp
    simp_rw [h1]
    simp
  rw [hsum_zind]
  unfold symProg
  rw [Finset.sum_image]
  · -- Pair `j` and `-j` in `Icc (-(L-1)) (L-1)`
    have hsplit : Finset.Icc (-(L - 1 : ℤ)) (L - 1 : ℤ) =
        insert 0 ((Finset.Icc 1 (L - 1)).image (fun j : ℕ ↦ (j : ℤ)) ∪
          (Finset.Icc 1 (L - 1)).image (fun j : ℕ ↦ -(j : ℤ))) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hj
        rcases lt_trichotomy j 0 with hlt | rfl | hgt
        · right; right; refine ⟨(-j).toNat, ⟨by omega, by omega⟩, by omega⟩
        · left; rfl
        · right; left; refine ⟨j.toNat, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) <;> omega
    have h0not : (0 : ℤ) ∉ (Finset.Icc 1 (L - 1)).image (fun j : ℕ ↦ (j : ℤ)) ∪
        (Finset.Icc 1 (L - 1)).image (fun j : ℕ ↦ -(j : ℤ)) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or]
      exact ⟨by rintro ⟨a, ha, h⟩; omega, by rintro ⟨a, ha, h⟩; omega⟩
    have hdisj : Disjoint ((Finset.Icc 1 (L - 1)).image (fun j : ℕ ↦ (j : ℤ)))
        ((Finset.Icc 1 (L - 1)).image (fun j : ℕ ↦ -(j : ℤ))) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨b, hb, hEq⟩
      simp only [Finset.mem_Icc] at ha hb
      omega
    rw [hsplit, Finset.sum_insert h0not, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h ↦ Int.natCast_inj.mp h),
      Finset.sum_image (fun _ _ _ _ h ↦ by omega),
      Int.cast_zero, zero_mul, mul_zero, ep_zero, ← Finset.sum_add_distrib]
    have hpair : ∀ j ∈ Finset.Icc 1 (L - 1),
        ep p (r * ((Int.cast (j : ℤ) : ZMod p) * d)) +
          ep p (r * ((Int.cast (-(j : ℤ)) : ZMod p) * d)) =
          2 * (Real.cos (2 * Real.pi * (j : ℝ) * (((r * d).val : ℝ) / (p : ℝ))) : ℂ) := by
      intro j _
      have harg1 : r * ((Int.cast (j : ℤ) : ZMod p) * d) = (j : ZMod p) * (r * d) := by
        simp only [Int.cast_natCast]; ring
      have harg2 : r * ((Int.cast (-(j : ℤ)) : ZMod p) * d) = -((j : ZMod p) * (r * d)) := by
        simp only [Int.cast_neg, Int.cast_natCast]; ring
      rw [harg1, harg2]
      have hmul_ep : ep p ((j : ZMod p) * (r * d)) =
          Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) * ((r * d).val : ℂ)) / (p : ℂ)) := by
        have hcast : ((j : ZMod p) * (r * d)) = ((j * (r * d).val : ℕ) : ZMod p) := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val]
        rw [hcast, ep_natCast]
        push_cast; ring_nf
      have hneg_ep : ep p (-((j : ZMod p) * (r * d))) =
          Complex.exp (-(2 * Real.pi * Complex.I * ((j : ℂ) * ((r * d).val : ℂ)) / (p : ℂ))) := by
        rw [ep_neg, hmul_ep, ← Complex.exp_conj]
        congr 1
        simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]
        ring
      rw [hmul_ep, hneg_ep]
      set θ : ℝ := 2 * Real.pi * (j : ℝ) * (((r * d).val : ℝ) / (p : ℝ))
      have hθ1 : 2 * ↑Real.pi * I * (↑j * ↑(r * d).val) / ↑p = (θ : ℂ) * I := by
        dsimp only [θ]; push_cast; ring
      rw [hθ1, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
      ring
    rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum]
    unfold gVal
    set Sr : ℝ := ∑ j ∈ Finset.Icc 1 (L - 1),
      Real.cos (2 * Real.pi * (j : ℝ) * (((r * d).val : ℝ) / (p : ℝ)))
    have hSc : ∑ j ∈ Finset.Icc 1 (L - 1),
        (Real.cos (2 * Real.pi * (j : ℝ) * (((r * d).val : ℝ) / (p : ℝ))) : ℂ) = (Sr : ℂ) := by
      dsimp only [Sr]; rw [Complex.ofReal_sum]
    rw [hSc]
    have hnat : ((2 * L - 1 : ℕ) : ℂ) = (2 * (L : ℂ) - 1) := by
      have h1 : 1 ≤ 2 * L := by omega
      rw [Nat.cast_sub h1]; push_cast; rfl
    have h2L_ne : (2 * (L : ℂ) - 1) ≠ 0 := by exact_mod_cast h2L0
    push_cast
    rw [hnat]
    field_simp [h2L_ne]
  · intro j₁ hj₁ j₂ hj₂ hEq
    dsimp only at hEq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
    have hmul : ((j₁ : ZMod p) - (j₂ : ZMod p)) * d = 0 := by
      rw [sub_mul, hEq, sub_self]
    have hsub0 : ((j₁ - j₂ : ℤ) : ZMod p) = 0 := by
      rw [Int.cast_sub]; exact (mul_eq_zero.mp hmul).resolve_right hd
    have hdvd : (p : ℤ) ∣ j₁ - j₂ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hsub0
    rcases hdvd with ⟨k, hk⟩
    have hp_gt : 2 * (L : ℤ) - 1 < (p : ℤ) := by omega
    have hk0 : k = 0 := by nlinarith
    subst hk0
    omega

lemma abs_gVal_le_one {p L : ℕ} (hL1 : 1 ≤ L) (d r : ZMod p) : |gVal p L d r| ≤ 1 := by
  unfold gVal
  have hden : (0 : ℝ) < 2 * (L : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    linarith
  rw [abs_mul, abs_inv, abs_of_pos hden, inv_mul_le_iff₀ hden, mul_one]
  calc |1 + 2 * ∑ j ∈ Finset.Icc 1 (L - 1),
          Real.cos (2 * Real.pi * (j : ℝ) * (((r * d).val : ℝ) / (p : ℝ)))|
      ≤ |1| + |2 * ∑ j ∈ Finset.Icc 1 (L - 1),
          Real.cos (2 * Real.pi * (j : ℝ) * (((r * d).val : ℝ) / (p : ℝ)))| := abs_add_le _ _
    _ = 1 + 2 * |∑ j ∈ Finset.Icc 1 (L - 1),
          Real.cos (2 * Real.pi * (j : ℝ) * (((r * d).val : ℝ) / (p : ℝ)))| := by
        rw [abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 1 + 2 * ∑ j ∈ Finset.Icc 1 (L - 1),
          |Real.cos (2 * Real.pi * (j : ℝ) * (((r * d).val : ℝ) / (p : ℝ)))| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ 1 + 2 * ∑ _j ∈ Finset.Icc 1 (L - 1), (1 : ℝ) := by
        gcongr; exact Real.abs_cos_le_one _
    _ = 1 + 2 * ((L - 1 : ℕ) : ℝ) := by simp
    _ = 2 * (L : ℝ) - 1 := by rw [Nat.cast_sub hL1]; push_cast; ring

lemma sum_sq_Icc_le (m : ℕ) :
    6 * ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ 2 = (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]
    push_cast
    ring

lemma abs_one_sub_gVal_sq_le {p L : ℕ} (hL1 : 1 ≤ L) (d r : ZMod p) :
    |1 - gVal p L d r ^ 2| ≤ 14 * (L : ℝ) ^ 2 * distToInt (((r * d).val : ℝ) / (p : ℝ)) ^ 2 := by
  have hden : (0 : ℝ) < 2 * (L : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    linarith
  have habs := abs_gVal_le_one hL1 d r
  have hg_le1 : gVal p L d r ≤ 1 := (abs_le.mp habs).2
  have hg_ge : -1 ≤ gVal p L d r := (abs_le.mp habs).1
  have h1sub_nonneg : 0 ≤ 1 - gVal p L d r := by linarith
  have hfac : |1 - gVal p L d r ^ 2| ≤ 2 * (1 - gVal p L d r) := by
    have hEq : 1 - gVal p L d r ^ 2 = (1 + gVal p L d r) * (1 - gVal p L d r) := by ring
    rw [hEq, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg h1sub_nonneg]
    nlinarith
  set t : ℝ := ((r * d).val : ℝ) / (p : ℝ)
  have h1sub : 1 - gVal p L d r = ((2 * L - 1 : ℝ)⁻¹) *
      (2 * ∑ j ∈ Finset.Icc 1 (L - 1), (1 - Real.cos (2 * Real.pi * ((j : ℝ) * t)))) := by
    unfold gVal
    have hsum1 : ∑ _j ∈ Finset.Icc 1 (L - 1), (1 : ℝ) = (L : ℝ) - 1 := by
      simp [Nat.cast_sub hL1]
    set S := ∑ j ∈ Finset.Icc 1 (L - 1),
      Real.cos (2 * Real.pi * (j : ℝ) * (((r * d).val : ℝ) / (p : ℝ)))
    have hdiff : ∑ j ∈ Finset.Icc 1 (L - 1), (1 - Real.cos (2 * Real.pi * ((j : ℝ) * t))) =
        ((L : ℝ) - 1) - S := by
      rw [Finset.sum_sub_distrib, hsum1]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; dsimp only [t]; ring
    rw [hdiff]
    field_simp [hden.ne']
    ring
  have hsum_le : ∑ j ∈ Finset.Icc 1 (L - 1), (1 - Real.cos (2 * Real.pi * ((j : ℝ) * t))) ≤
      2 * Real.pi ^ 2 * distToInt t ^ 2 * ∑ j ∈ Finset.Icc 1 (L - 1), (j : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc 1 - Real.cos (2 * Real.pi * ((j : ℝ) * t))
        ≤ 2 * Real.pi ^ 2 * distToInt ((j : ℝ) * t) ^ 2 := one_sub_cos_two_pi_mul_le _
      _ ≤ 2 * Real.pi ^ 2 * ((j : ℝ) * distToInt t) ^ 2 := by
          refine mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (distToInt_nonneg _) (distToInt_nat_mul_le j t) 2) (by positivity)
      _ = 2 * Real.pi ^ 2 * distToInt t ^ 2 * (j : ℝ) ^ 2 := by ring
  have hsq_sum : ∑ j ∈ Finset.Icc 1 (L - 1), (j : ℝ) ^ 2 =
      ((L : ℝ) - 1) * (L : ℝ) * (2 * (L : ℝ) - 1) / 6 := by
    have h := sum_sq_Icc_le (L - 1)
    rw [Nat.cast_sub hL1] at h
    push_cast at h
    linarith
  have h1sub_le : 1 - gVal p L d r ≤ (2 * Real.pi ^ 2 / 3) * (L : ℝ) ^ 2 * distToInt t ^ 2 := by
    rw [h1sub]
    calc ((2 * L - 1 : ℝ)⁻¹) *
          (2 * ∑ j ∈ Finset.Icc 1 (L - 1), (1 - Real.cos (2 * Real.pi * ((j : ℝ) * t))))
        ≤ ((2 * L - 1 : ℝ)⁻¹) *
          (2 * (2 * Real.pi ^ 2 * distToInt t ^ 2 *
            (((L : ℝ) - 1) * (L : ℝ) * (2 * (L : ℝ) - 1) / 6))) := by
          rw [← hsq_sum]; gcongr
      _ = (2 * Real.pi ^ 2 / 3) * (((L : ℝ) - 1) * (L : ℝ)) * distToInt t ^ 2 := by
          field_simp [hden.ne']; ring
      _ ≤ (2 * Real.pi ^ 2 / 3) * (L : ℝ) ^ 2 * distToInt t ^ 2 := by
          have hLge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
          have : ((L : ℝ) - 1) * (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
          gcongr
  have hpi : 4 * Real.pi ^ 2 / 3 ≤ 14 := by
    have h := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  calc |1 - gVal p L d r ^ 2|
      ≤ 2 * (1 - gVal p L d r) := hfac
    _ ≤ 2 * ((2 * Real.pi ^ 2 / 3) * (L : ℝ) ^ 2 * distToInt t ^ 2) := by gcongr
    _ = (4 * Real.pi ^ 2 / 3) * ((L : ℝ) ^ 2 * distToInt t ^ 2) := by ring
    _ ≤ 14 * ((L : ℝ) ^ 2 * distToInt t ^ 2) := by gcongr
    _ = 14 * (L : ℝ) ^ 2 * distToInt t ^ 2 := by ring

/-! ### Granularization partition `I_i`, Proposition 3, Proposition 4, Proposition 5, Proposition 6 -/

/-- Partition `ZMod p` into `M` arithmetic progressions of common difference `d`:
`I_i = {λ * d | i * p / M ≤ λ < (i + 1) * p / M}`. -/
def progPart (p M : ℕ) (d : ZMod p) (i : Fin M) : Finset (ZMod p) :=
  (Finset.Ico (i.val * p / M) ((i.val + 1) * p / M)).image (fun lam : ℕ ↦ (lam : ZMod p) * d)

lemma progPart_card_bounds {p M : ℕ} [Fact p.Prime] (hM : 1 ≤ M) (_hMp : M ≤ p)
    {d : ZMod p} (hd : d ≠ 0) (i : Fin M) :
    p / M ≤ (progPart p M d i).card ∧ (progPart p M d i).card ≤ p / M + 1 := by
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  unfold progPart
  rw [Finset.card_image_of_injOn]
  · rw [Nat.card_Ico]
    have h1 : i.val * p / M + p / M ≤ (i.val + 1) * p / M := by
      have hm1 : M * (i.val * p / M) ≤ i.val * p := Nat.mul_div_le (i.val * p) M
      have hm2 : M * (p / M) ≤ p := Nat.mul_div_le p M
      have hmul : (i.val + 1) * p = i.val * p + p := by ring
      rw [hmul]
      have : M * (i.val * p / M + p / M) ≤ i.val * p + p := by linarith
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using this)
    have h2 : (i.val + 1) * p / M ≤ i.val * p / M + p / M + 1 := by
      have hdiv1 := Nat.div_add_mod (i.val * p) M
      have hdiv2 := Nat.div_add_mod p M
      have hmul : (i.val + 1) * p = i.val * p + p := by ring
      rw [hmul]
      have hmod1 : i.val * p % M < M := Nat.mod_lt _ (by omega)
      have hmod2 : p % M < M := Nat.mod_lt _ (by omega)
      have : i.val * p + p < M * (i.val * p / M + p / M + 2) := by nlinarith
      have hlt : (i.val * p + p) / M < i.val * p / M + p / M + 2 :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [mul_comm] using this)
      omega
    exact ⟨Nat.le_sub_of_add_le' h1, Nat.sub_le_of_le_add (by linarith [h2])⟩
  · intro a ha b hb hEq
    dsimp only at hEq
    simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
    have hlt_p : (i.val + 1) * p / M ≤ p := by
      have : (i.val + 1) * p ≤ M * p := Nat.mul_le_mul_right p i.isLt
      exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by nlinarith)
    have ha_lt : a < p := lt_of_lt_of_le ha.2 hlt_p
    have hb_lt : b < p := lt_of_lt_of_le hb.2 hlt_p
    have hsub : ((a : ZMod p) - (b : ZMod p)) * d = 0 := by rw [sub_mul, hEq, sub_self]
    have hcast : (a : ZMod p) = (b : ZMod p) := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hd)
    have hv := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hv

lemma progPart_pairwiseDisjoint {p M : ℕ} [Fact p.Prime] (hM : 1 ≤ M)
    {d : ZMod p} (hd : d ≠ 0) :
    ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint (progPart p M d) := by
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  intro i _ j _ hne
  change Disjoint (progPart p M d i) (progPart p M d j)
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rcases Finset.mem_image.mp hxi with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hxj with ⟨b, hb, hEq⟩
  rw [Finset.mem_Ico] at ha hb
  have hlt_i : (i.val + 1) * p / M ≤ p := by
    have : (i.val + 1) * p ≤ M * p := Nat.mul_le_mul_right p i.isLt
    exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by nlinarith)
  have hlt_j : (j.val + 1) * p / M ≤ p := by
    have : (j.val + 1) * p ≤ M * p := Nat.mul_le_mul_right p j.isLt
    exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by nlinarith)
  have ha_lt : a < p := lt_of_lt_of_le ha.2 hlt_i
  have hb_lt : b < p := lt_of_lt_of_le hb.2 hlt_j
  have hsub : ((b : ZMod p) - (a : ZMod p)) * d = 0 := by rw [sub_mul, hEq, sub_self]
  have hcast : (b : ZMod p) = (a : ZMod p) := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hd)
  have hab : b = a := by
    have hv := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt hb_lt, ZMod.val_natCast_of_lt ha_lt] at hv
  subst hab
  have hne_val : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne_val with hlt | hgt
  · have : (i.val + 1) * p / M ≤ j.val * p / M :=
      Nat.div_le_div_right (Nat.mul_le_mul_right p hlt)
    omega
  · have : (j.val + 1) * p / M ≤ i.val * p / M :=
      Nat.div_le_div_right (Nat.mul_le_mul_right p hgt)
    omega

lemma progPart_biUnion_univ {p M : ℕ} [Fact p.Prime] (hM : 1 ≤ M)
    {d : ZMod p} (hd : d ≠ 0) :
    Finset.univ.biUnion (progPart p M d) = Finset.univ := by
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  let lam := (x * d⁻¹).val
  have hlam : lam < p := ZMod.val_lt _
  -- Find `i : Fin M` with `i * p / M ≤ lam < (i + 1) * p / M`
  -- Take `i := (lam * M + M - 1) / p`? Better: pick the max `i < M` with `i * p / M ≤ lam`!
  let S := (Finset.univ : Finset (Fin M)).filter (fun i ↦ i.val * p / M ≤ lam)
  have hS_ne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  let i := S.max' hS_ne
  have hiS : i ∈ S := Finset.max'_mem S hS_ne
  have hi_le : i.val * p / M ≤ lam := (Finset.mem_filter.mp hiS).2
  have hi_lt : lam < (i.val + 1) * p / M := by
    by_cases hlast : i.val + 1 = M
    · rw [hlast, Nat.mul_div_cancel_left p (by omega)]; exact hlam
    · have hj_lt : i.val + 1 < M := by omega
      let j : Fin M := ⟨i.val + 1, hj_lt⟩
      by_contra hge; push Not at hge
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
      have : j ≤ i := Finset.le_max' S j hjS
      exact Nat.not_lt.mpr this (Nat.lt_succ_self i.val)
  refine ⟨i, Finset.mem_image.mpr ⟨lam, Finset.mem_Ico.mpr ⟨hi_le, hi_lt⟩, ?_⟩⟩
  simp [lam, mul_assoc, inv_mul_cancel₀ hd]

/-- The granularization `A'` of `A ⊆ ZMod p` with parameters `M, d, ε₁`. -/
noncomputable def granularIndex {p : ℕ} (A : Finset (ZMod p)) (M : ℕ) (d : ZMod p) (ε₁ : ℝ) :
    Finset (Fin M) :=
  open scoped Classical in
  Finset.univ.filter (fun i : Fin M ↦ ε₁ * ((progPart p M d i).card : ℝ) ≤ ((A ∩ progPart p M d i).card : ℝ))

noncomputable def granularSet {p : ℕ} (A : Finset (ZMod p)) (M : ℕ) (d : ZMod p) (ε₁ : ℝ) :
    Finset (ZMod p) :=
  (granularIndex A M d ε₁).biUnion (progPart p M d)

/-- Equation (3) of Green (2004): `|A \ A'| ≤ ε₁ * p`. -/
lemma card_sdiff_granularSet_le {p M : ℕ} [Fact p.Prime] (hM : 1 ≤ M)
    (A : Finset (ZMod p)) {d : ZMod p} (hd : d ≠ 0) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ((A \ granularSet A M d ε₁).card : ℝ) ≤ ε₁ * (p : ℝ) := by
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  classical
  let T := granularIndex A M d ε₁
  have hsub : A \ granularSet A M d ε₁ ⊆ (Finset.univ \ T).biUnion (fun i ↦ A ∩ progPart p M d i) := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxA, hxnot⟩
    have hmemU : x ∈ Finset.univ.biUnion (progPart p M d) := by
      rw [progPart_biUnion_univ hM hd]; exact Finset.mem_univ x
    rcases Finset.mem_biUnion.mp hmemU with ⟨i, _, hxi⟩
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hiT ↦ hxnot ?_⟩,
      Finset.mem_inter.mpr ⟨hxA, hxi⟩⟩
    exact Finset.mem_biUnion.mpr ⟨i, hiT, hxi⟩
  have hcard_le : ((A \ granularSet A M d ε₁).card : ℝ) ≤
      ∑ i ∈ Finset.univ \ T, ((A ∩ progPart p M d i).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc ((A \ granularSet A M d ε₁).card : ℝ)
      ≤ ∑ i ∈ Finset.univ \ T, ((A ∩ progPart p M d i).card : ℝ) := hcard_le
    _ ≤ ∑ i ∈ Finset.univ \ T, ε₁ * ((progPart p M d i).card : ℝ) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hnotT : i ∉ T := (Finset.mem_sdiff.mp hi).2
        by_contra hgt; push Not at hgt
        exact hnotT (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt.le⟩)
    _ ≤ ∑ i : Fin M, ε₁ * ((progPart p M d i).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ by positivity)
    _ = ε₁ * ((Finset.univ.biUnion (progPart p M d)).card : ℝ) := by
        rw [← Finset.mul_sum, ← Nat.cast_sum, Finset.card_biUnion (progPart_pairwiseDisjoint hM hd)]
    _ = ε₁ * (p : ℝ) := by rw [progPart_biUnion_univ hM hd, Finset.card_univ, ZMod.card]

/-- Good length definition (4) of Green (2004). -/
def IsGoodLength {p : ℕ} [NeZero p] (A : Finset (ZMod p)) (L : ℕ) (δ : ℝ) (d : ZMod p) : Prop :=
  d ≠ 0 ∧ ∀ r : ZMod p, r ≠ 0 → δ * (p : ℝ) ≤ ‖fhat (zind A) r‖ →
    distToInt (((r * d).val : ℝ) / (p : ℝ)) ≤
      (1 / (4 * (L : ℝ))) * (δ * (p : ℝ) / ‖fhat (zind A) r‖) ^ ((1 : ℝ) / 2)

/-- Proposition 3 of Green (2004): if `d` is a good length for `A`, then at most `ε₃ * p`
elements `n ∈ ZMod p` satisfy `(A' ⋆ A') n ≥ ε₂ * p` while `(A ⋆ A) n = 0`. -/
lemma prop3_good_length {p M : ℕ} [Fact p.Prime] (hM : 3 ≤ M) (hMp : 4 * M ≤ p)
    (A : Finset (ZMod p))
    {ε₁ ε₂ ε₃ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃)
    {d : ZMod p}
    (hgood : IsGoodLength A (p / M + 1) ((1 / 16 : ℝ) * ε₁ ^ 2 * ε₂ * ε₃ ^ ((1 : ℝ) / 2)) d) :
    let A' := granularSet A M d ε₁
    let B := Finset.univ.filter (fun n : ZMod p ↦
      ε₂ * (p : ℝ) ≤ ((A'.filter (fun x ↦ n - x ∈ A')).card : ℝ) ∧
      (A.filter (fun x ↦ n - x ∈ A)).card = 0)
    (B.card : ℝ) ≤ ε₃ * (p : ℝ) := by
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  classical
  intro A' B
  set L : ℕ := p / M + 1
  set δ : ℝ := (1 / 16 : ℝ) * ε₁ ^ 2 * ε₂ * ε₃ ^ ((1 : ℝ) / 2)
  have hδpos : 0 < δ := by positivity
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)
  have hdiv_ge4 : 4 ≤ p / M := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hL1 : 1 ≤ L := by omega
  have hLp : 2 * L - 1 < p := by
    have hmul : 3 * (p / M) ≤ p := (Nat.mul_le_mul_right (p / M) hM).trans (Nat.mul_div_le p M)
    omega
  have h2L_pos : (0 : ℝ) < ((2 * L - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * L - 1 by omega)
  have h2L_neC : ((2 * L - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast h2L_pos.ne'
  -- Normalized symmetric progression kernel `g` and smoothed indicator `h = 1_A ⋆ g`
  let g : ZMod p → ℂ := fun x ↦ ((2 * L - 1 : ℕ) : ℂ)⁻¹ * zind (symProg p L d) x
  let h : ZMod p → ℂ := zconv (zind A) g
  let hR : ZMod p → ℝ := fun x ↦ ((2 * L - 1 : ℕ) : ℝ)⁻¹ *
    ((A.filter (fun y ↦ x - y ∈ symProg p L d)).card : ℝ)
  have hh_eq : ∀ x : ZMod p, h x = (hR x : ℂ) := by
    intro x
    unfold h zconv g zind hR
    have hsum : ∑ y : ZMod p, (if y ∈ A then (1 : ℂ) else 0) *
        (((2 * L - 1 : ℕ) : ℂ)⁻¹ * (if x - y ∈ symProg p L d then 1 else 0)) =
        ((2 * L - 1 : ℕ) : ℂ)⁻¹ *
          ∑ y : ZMod p, if y ∈ A ∧ x - y ∈ symProg p L d then (1 : ℂ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y ∈ A <;> by_cases hxy : x - y ∈ symProg p L d <;> simp [hy, hxy]
    rw [hsum]
    have hfilt : ∑ y : ZMod p, (if y ∈ A ∧ x - y ∈ symProg p L d then (1 : ℂ) else 0) =
        ((A.filter (fun y ↦ x - y ∈ symProg p L d)).card : ℂ) := by
      rw [← Finset.sum_filter]
      have hEq : Finset.univ.filter (fun y ↦ y ∈ A ∧ x - y ∈ symProg p L d) =
          A.filter (fun y ↦ x - y ∈ symProg p L d) := by
        ext y; simp
      rw [hEq, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hfilt]; push_cast; rfl
  have hhR_nonneg : ∀ x : ZMod p, 0 ≤ hR x := fun x ↦ by unfold hR; positivity
  -- Lower bound `hR x ≥ ε₁ / 3` for every `x ∈ A'`
  have hhR_ge : ∀ x ∈ A', ε₁ / 3 ≤ hR x := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, hiT, hxi⟩
    have hi_dense : ε₁ * ((progPart p M d i).card : ℝ) ≤ ((A ∩ progPart p M d i).card : ℝ) :=
      (Finset.mem_filter.mp hiT).2
    have hcard_bd := progPart_card_bounds (by omega : 1 ≤ M) (by omega : M ≤ p) hgood.1 i
    have hsub : A ∩ progPart p M d i ⊆ A.filter (fun y ↦ x - y ∈ symProg p L d) := by
      intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hyA, hyi⟩
      refine Finset.mem_filter.mpr ⟨hyA, ?_⟩
      rcases Finset.mem_image.mp hxi with ⟨lam1, hlam1, rfl⟩
      rcases Finset.mem_image.mp hyi with ⟨lam2, hlam2, rfl⟩
      rw [Finset.mem_Ico] at hlam1 hlam2
      have hlen : (i.val + 1) * p / M ≤ i.val * p / M + p / M + 1 := by
        have h1 : (progPart p M d i).card = (i.val + 1) * p / M - i.val * p / M := by
          unfold progPart
          rw [Finset.card_image_of_injOn]
          · exact Nat.card_Ico _ _
          · intro a ha b hb hEq
            dsimp only at hEq
            simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
            have hlt_p : (i.val + 1) * p / M ≤ p := by
              have : (i.val + 1) * p ≤ M * p := Nat.mul_le_mul_right p i.isLt
              exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by nlinarith)
            have ha_lt : a < p := lt_of_lt_of_le ha.2 hlt_p
            have hb_lt : b < p := lt_of_lt_of_le hb.2 hlt_p
            have hsub0 : ((a : ZMod p) - (b : ZMod p)) * d = 0 := by rw [sub_mul, hEq, sub_self]
            have hcast : (a : ZMod p) = (b : ZMod p) := sub_eq_zero.mp ((mul_eq_zero.mp hsub0).resolve_right hgood.1)
            have hv := congrArg ZMod.val hcast
            rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hv
        omega
      have hL_eq : (L : ℤ) - 1 = (p / M : ℤ) := by dsimp only [L]; omega
      refine Finset.mem_image.mpr ⟨(lam1 : ℤ) - (lam2 : ℤ),
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      push_cast; ring
    have hcard_le : ((A ∩ progPart p M d i).card : ℝ) ≤
        ((A.filter (fun y ↦ x - y ∈ symProg p L d)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hratio : ((2 * L - 1 : ℕ) : ℝ) ≤ 3 * ((progPart p M d i).card : ℝ) := by
      have : 2 * L - 1 ≤ 3 * (progPart p M d i).card := by omega
      exact_mod_cast this
    unfold hR
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3), ← div_eq_inv_mul, div_mul_eq_mul_div,
      le_div_iff₀ h2L_pos]
    nlinarith
  -- Define `F := (1_A ⋆ 1_A) - (h ⋆ h)` and lower bound `‖F n‖` on `B`
  let F : ZMod p → ℂ := fun n ↦ zconv (zind A) (zind A) n - zconv h h n
  have hF_lb : ∀ n ∈ B, (ε₁ ^ 2 * ε₂ / 9) * (p : ℝ) ≤ ‖F n‖ := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨_, hA'conv, hA0⟩
    have hAA0 : zconv (zind A) (zind A) n = 0 := by
      unfold zconv zind
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hy : y ∈ A
      · have hny : n - y ∉ A := by
          intro hmem
          have hpos : 0 < (A.filter (fun x ↦ n - x ∈ A)).card :=
            Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hmem⟩⟩
          omega
        simp [hy, hny]
      · simp [hy]
    have hhh : zconv h h n = ((∑ x : ZMod p, hR x * hR (n - x) : ℝ) : ℂ) := by
      unfold zconv
      simp_rw [hh_eq]
      push_cast; rfl
    have hsum_nonneg : 0 ≤ ∑ x : ZMod p, hR x * hR (n - x) :=
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (hhR_nonneg x) (hhR_nonneg (n - x))
    have hnormF : ‖F n‖ = ∑ x : ZMod p, hR x * hR (n - x) := by
      simp only [F, hAA0, zero_sub, norm_neg, hhh, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hsum_nonneg]
    rw [hnormF]
    calc (ε₁ ^ 2 * ε₂ / 9) * (p : ℝ)
        = (ε₁ / 3) * (ε₁ / 3) * (ε₂ * (p : ℝ)) := by ring
      _ ≤ (ε₁ / 3) * (ε₁ / 3) * ((A'.filter (fun x ↦ n - x ∈ A')).card : ℝ) := by gcongr
      _ = ∑ _x ∈ A'.filter (fun x ↦ n - x ∈ A'), (ε₁ / 3) * (ε₁ / 3) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ A'.filter (fun x ↦ n - x ∈ A'), hR x * hR (n - x) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          rcases Finset.mem_filter.mp hx with ⟨hx1, hx2⟩
          exact mul_le_mul (hhR_ge x hx1) (hhR_ge (n - x) hx2) (by positivity) (hhR_nonneg x)
      _ ≤ ∑ x : ZMod p, hR x * hR (n - x) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun x _ _ ↦ mul_nonneg (hhR_nonneg x) (hhR_nonneg (n - x)))
  -- Compute `fhat F r` and prove pointwise bound `‖fhat F r‖ ^ 2 ≤ (δ * p) ^ 2 * ‖fhat (zind A) r‖ ^ 2`
  have hfhat_g : ∀ r : ZMod p, fhat g r = (gVal p L d r : ℂ) := by
    intro r
    have hlin : fhat g r = ((2 * L - 1 : ℕ) : ℂ)⁻¹ * fhat (zind (symProg p L d)) r := by
      unfold fhat g
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hlin, fhat_symProg hL1 hLp hgood.1 r, inv_mul_cancel_left₀ h2L_neC]
  have hfhat_F : ∀ r : ZMod p, fhat F r = fhat (zind A) r ^ 2 * ((1 - gVal p L d r ^ 2 : ℝ) : ℂ) := by
    intro r
    have hsub_lin : fhat F r = fhat (zconv (zind A) (zind A)) r - fhat (zconv h h) r := by
      unfold fhat F
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hsub_lin, fhat_zconv, fhat_zconv, fhat_zconv, hfhat_g]
    push_cast; ring
  have hpointwise : ∀ r : ZMod p, ‖fhat F r‖ ^ 2 ≤ (δ * (p : ℝ)) ^ 2 * ‖fhat (zind A) r‖ ^ 2 := by
    intro r
    rw [hfhat_F r, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    by_cases hr0 : r = 0
    · subst hr0
      have hg0 : gVal p L d 0 = 1 := by
        unfold gVal
        simp only [zero_mul, ZMod.val_zero, Nat.cast_zero, zero_div, mul_zero, Real.cos_zero,
          Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        rw [show L - 1 + 1 - 1 = L - 1 by omega, Nat.cast_sub hL1]; push_cast
        have hden : (2 * (L : ℝ) - 1) ≠ 0 := by
          have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
          linarith
        field_simp [hden]; ring
      rw [hg0]; norm_num; positivity
    · by_cases hbig : δ * (p : ℝ) ≤ ‖fhat (zind A) r‖
      · have hdist := hgood.2 r hr0 hbig
        have habs_le := abs_one_sub_gVal_sq_le hL1 d r
        have h1sub : |1 - gVal p L d r ^ 2| ≤ δ * (p : ℝ) / ‖fhat (zind A) r‖ := by
          have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
          have hfpos : 0 < ‖fhat (zind A) r‖ := lt_of_lt_of_le (by positivity) hbig
          have hsq_dist : distToInt (((r * d).val : ℝ) / (p : ℝ)) ^ 2 ≤
              (1 / (16 * (L : ℝ) ^ 2)) * (δ * (p : ℝ) / ‖fhat (zind A) r‖) := by
            have h1 := pow_le_pow_left₀ (distToInt_nonneg _) hdist 2
            rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity),
              show ((1 : ℝ) / 2) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at h1
            calc distToInt (((r * d).val : ℝ) / (p : ℝ)) ^ 2
                ≤ (1 / (4 * (L : ℝ))) ^ 2 * (δ * (p : ℝ) / ‖fhat (zind A) r‖) := h1
              _ = (1 / (16 * (L : ℝ) ^ 2)) * (δ * (p : ℝ) / ‖fhat (zind A) r‖) := by ring
          calc |1 - gVal p L d r ^ 2|
              ≤ 14 * (L : ℝ) ^ 2 * distToInt (((r * d).val : ℝ) / (p : ℝ)) ^ 2 := habs_le
            _ ≤ 14 * (L : ℝ) ^ 2 * ((1 / (16 * (L : ℝ) ^ 2)) * (δ * (p : ℝ) / ‖fhat (zind A) r‖)) := by
                gcongr
            _ = (7 / 8 : ℝ) * (δ * (p : ℝ) / ‖fhat (zind A) r‖) := by field_simp [hLpos.ne']; ring
            _ ≤ δ * (p : ℝ) / ‖fhat (zind A) r‖ := by nlinarith [div_pos (mul_pos hδpos hp_pos) hfpos]
        have hfpos : 0 < ‖fhat (zind A) r‖ := lt_of_lt_of_le (by positivity) hbig
        have hmul_le : ‖fhat (zind A) r‖ ^ 2 * |1 - gVal p L d r ^ 2| ≤
            (δ * (p : ℝ)) * ‖fhat (zind A) r‖ := by
          calc ‖fhat (zind A) r‖ ^ 2 * |1 - gVal p L d r ^ 2|
              ≤ ‖fhat (zind A) r‖ ^ 2 * (δ * (p : ℝ) / ‖fhat (zind A) r‖) := by gcongr
            _ = (δ * (p : ℝ)) * ‖fhat (zind A) r‖ := by field_simp [hfpos.ne']
        calc (‖fhat (zind A) r‖ ^ 2 * |1 - gVal p L d r ^ 2|) ^ 2
            ≤ ((δ * (p : ℝ)) * ‖fhat (zind A) r‖) ^ 2 := pow_le_pow_left₀ (by positivity) hmul_le 2
          _ = (δ * (p : ℝ)) ^ 2 * ‖fhat (zind A) r‖ ^ 2 := by ring
      · push Not at hbig
        have habs1 : |1 - gVal p L d r ^ 2| ≤ 1 := by
          have hg := abs_gVal_le_one hL1 d r
          have hsq : gVal p L d r ^ 2 ≤ 1 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (gVal p L d r)]
          rw [abs_of_nonneg (by linarith)]
          nlinarith [sq_nonneg (gVal p L d r)]
        have hmul_le : ‖fhat (zind A) r‖ ^ 2 * |1 - gVal p L d r ^ 2| ≤
            (δ * (p : ℝ)) * ‖fhat (zind A) r‖ := by
          calc ‖fhat (zind A) r‖ ^ 2 * |1 - gVal p L d r ^ 2|
              ≤ ‖fhat (zind A) r‖ ^ 2 * 1 := by gcongr
            _ = ‖fhat (zind A) r‖ * ‖fhat (zind A) r‖ := by ring
            _ ≤ (δ * (p : ℝ)) * ‖fhat (zind A) r‖ := by gcongr
        calc (‖fhat (zind A) r‖ ^ 2 * |1 - gVal p L d r ^ 2|) ^ 2
            ≤ ((δ * (p : ℝ)) * ‖fhat (zind A) r‖) ^ 2 := pow_le_pow_left₀ (by positivity) hmul_le 2
          _ = (δ * (p : ℝ)) ^ 2 * ‖fhat (zind A) r‖ ^ 2 := by ring
  -- Combine lower bound and Parseval upper bound
  have hLHS : (B.card : ℝ) * ((ε₁ ^ 2 * ε₂ / 9) * (p : ℝ)) ^ 2 ≤ ∑ n : ZMod p, ‖F n‖ ^ 2 := by
    calc (B.card : ℝ) * ((ε₁ ^ 2 * ε₂ / 9) * (p : ℝ)) ^ 2
        = ∑ _n ∈ B, ((ε₁ ^ 2 * ε₂ / 9) * (p : ℝ)) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ B, ‖F n‖ ^ 2 :=
          Finset.sum_le_sum fun n hn ↦ pow_le_pow_left₀ (by positivity) (hF_lb n hn) 2
      _ ≤ ∑ n : ZMod p, ‖F n‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ by positivity)
  have hRHS : ∑ n : ZMod p, ‖F n‖ ^ 2 ≤ δ ^ 2 * (p : ℝ) ^ 3 := by
    rw [parseval_zmod F]
    have hA_le_p : (A.card : ℝ) ≤ (p : ℝ) := by
      have : A.card ≤ p := by simpa [ZMod.card] using Finset.card_le_univ A
      exact_mod_cast this
    calc (p : ℝ)⁻¹ * ∑ r : ZMod p, ‖fhat F r‖ ^ 2
        ≤ (p : ℝ)⁻¹ * ∑ r : ZMod p, (δ * (p : ℝ)) ^ 2 * ‖fhat (zind A) r‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hpointwise r) (by positivity)
      _ = (p : ℝ)⁻¹ * ((δ * (p : ℝ)) ^ 2 * ∑ r : ZMod p, ‖fhat (zind A) r‖ ^ 2) := by
          rw [← Finset.mul_sum]
      _ = (p : ℝ)⁻¹ * ((δ * (p : ℝ)) ^ 2 * ((A.card : ℝ) * (p : ℝ))) := by rw [parseval_zind A]
      _ = δ ^ 2 * (A.card : ℝ) * (p : ℝ) ^ 2 := by field_simp [hp_pos.ne']
      _ ≤ δ ^ 2 * (p : ℝ) * (p : ℝ) ^ 2 := by gcongr
      _ = δ ^ 2 * (p : ℝ) ^ 3 := by ring
  have hδsq : δ ^ 2 = (1 / 256 : ℝ) * ε₁ ^ 4 * ε₂ ^ 2 * ε₃ := by
    dsimp only [δ]
    have hsq3 : (ε₃ ^ ((1 : ℝ) / 2)) ^ 2 = ε₃ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε₃.le]; norm_num
    calc ((1 / 16 : ℝ) * ε₁ ^ 2 * ε₂ * ε₃ ^ ((1 : ℝ) / 2)) ^ 2
        = (1 / 256 : ℝ) * ε₁ ^ 4 * ε₂ ^ 2 * (ε₃ ^ ((1 : ℝ) / 2)) ^ 2 := by ring
      _ = (1 / 256 : ℝ) * ε₁ ^ 4 * ε₂ ^ 2 * ε₃ := by rw [hsq3]
  have hden_pos : 0 < ((ε₁ ^ 2 * ε₂ / 9) * (p : ℝ)) ^ 2 := by positivity
  have hcmp : (B.card : ℝ) * ((ε₁ ^ 2 * ε₂ / 9) * (p : ℝ)) ^ 2 ≤
      (ε₃ * (p : ℝ)) * ((ε₁ ^ 2 * ε₂ / 9) * (p : ℝ)) ^ 2 := by
    calc (B.card : ℝ) * ((ε₁ ^ 2 * ε₂ / 9) * (p : ℝ)) ^ 2
        ≤ δ ^ 2 * (p : ℝ) ^ 3 := hLHS.trans hRHS
      _ = (1 / 256 : ℝ) * ε₁ ^ 4 * ε₂ ^ 2 * ε₃ * (p : ℝ) ^ 3 := by rw [hδsq]
      _ ≤ (1 / 81 : ℝ) * ε₁ ^ 4 * ε₂ ^ 2 * ε₃ * (p : ℝ) ^ 3 := by
          have : 0 ≤ ε₁ ^ 4 * ε₂ ^ 2 * ε₃ * (p : ℝ) ^ 3 := by positivity
          linarith
      _ = (ε₃ * (p : ℝ)) * ((ε₁ ^ 2 * ε₂ / 9) * (p : ℝ)) ^ 2 := by ring
  exact le_of_mul_le_mul_right hcmp hden_pos

/-- Number of additive triples in `ZMod p` inside a finset `S ⊆ ZMod p`. -/
def zmodTriples {p : ℕ} (S : Finset (ZMod p)) : Finset (ZMod p × ZMod p × ZMod p) :=
  (S ×ˢ (S ×ˢ S)).filter (fun t ↦ t.1 + t.2.1 = t.2.2)

set_option maxHeartbeats 1200000 in
/-- Proposition 4 of Green (2004): if `A ⊆ ZMod p` is sum-free in `ZMod p` and `d` satisfies
the conclusion of Proposition 3, then `A' = granularSet A M d ε` has at most `ε * p^2`
additive triples in `ZMod p`. -/
lemma prop4_granular_almost_sumfree {p M : ℕ} [Fact p.Prime]
    (hM : 10 ≤ M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hMp : 100 * (M : ℝ) ≤ ε * (p : ℝ))
    {A : Finset (ZMod p)} (hAsf : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A)
    {d : ZMod p} (hd : d ≠ 0)
    (hprop3 :
      let A' := granularSet A M d ε
      let ε₂ := (ε ^ 2) / 192
      let ε₃ := (ε ^ 2) / 12
      ((Finset.univ.filter (fun n : ZMod p ↦
        ε₂ * (p : ℝ) ≤ ((A'.filter (fun x ↦ n - x ∈ A')).card : ℝ) ∧
        (A.filter (fun x ↦ n - x ∈ A)).card = 0)).card : ℝ) ≤ ε₃ * (p : ℝ)) :
    ((zmodTriples (granularSet A M d ε)).card : ℝ) ≤ ε * (p : ℝ) ^ 2 := by
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  classical
  set A' := granularSet A M d ε
  set T := granularIndex A M d ε
  set α : ℝ := ε / 6
  set ε₂ : ℝ := (ε ^ 2) / 192
  set ε₃ : ℝ := (ε ^ 2) / 12
  set s : ℕ := p / M
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)
  have hM_le_p : M ≤ p := by
    have : (100 : ℝ) * (M : ℝ) ≤ (p : ℝ) := hMp.trans (by nlinarith)
    have : 100 * M ≤ p := by exact_mod_cast this
    omega
  have hs_ge : (100 : ℝ) / ε - 1 ≤ (s : ℝ) := by
    have hdiv : (p : ℝ) < (M : ℝ) * ((s : ℝ) + 1) := by
      have : p < M * (p / M + 1) := by
        have := Nat.div_add_mod p M
        have := Nat.mod_lt p (by omega : 0 < M)
        nlinarith
      exact_mod_cast this
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    rw [sub_le_iff_le_add, div_le_iff₀ hε0]
    nlinarith
  have hs_ge99 : 99 ≤ s := by
    have : (99 : ℝ) ≤ (s : ℝ) := by
      have : (100 : ℝ) ≤ 100 / ε := by rw [le_div_iff₀ hε0]; linarith
      linarith
    exact_mod_cast this
  have hεs_ge : (99 : ℝ) ≤ ε * (s : ℝ) := by
    have h1 : 100 - ε ≤ ε * (s : ℝ) := by
      have := mul_le_mul_of_nonneg_left hs_ge hε0.le
      rw [mul_sub, mul_div_cancel₀ _ hε0.ne', mul_one] at this
      exact this
    linarith
  -- Helper endpoints `a i = i * p / M`, `b i = (i + 1) * p / M`
  let a : Fin M → ℕ := fun i ↦ i.val * p / M
  let b : Fin M → ℕ := fun i ↦ (i.val + 1) * p / M
  have hab_bd : ∀ i : Fin M, s ≤ b i - a i ∧ b i - a i ≤ s + 1 := by
    intro i
    have hcard := progPart_card_bounds (by omega : 1 ≤ M) hM_le_p hd i
    have hEq : (progPart p M d i).card = b i - a i := by
      unfold progPart
      rw [Finset.card_image_of_injOn]
      · exact Nat.card_Ico _ _
      · intro x hx y hy hxy
        dsimp only at hxy
        simp only [Finset.mem_coe, Finset.mem_Ico] at hx hy
        have hlt : b i ≤ p := by
          have : (i.val + 1) * p ≤ M * p := Nat.mul_le_mul_right p i.isLt
          exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by nlinarith)
        have hx_lt : x < p := lt_of_lt_of_le hx.2 hlt
        have hy_lt : y < p := lt_of_lt_of_le hy.2 hlt
        have hsub0 : ((x : ZMod p) - (y : ZMod p)) * d = 0 := by rw [sub_mul, hxy, sub_self]
        have hcast : (x : ZMod p) = (y : ZMod p) := sub_eq_zero.mp ((mul_eq_zero.mp hsub0).resolve_right hd)
        have hv := congrArg ZMod.val hcast
        rwa [ZMod.val_natCast_of_lt hx_lt, ZMod.val_natCast_of_lt hy_lt] at hv
    omega
  have hb_le_p : ∀ i : Fin M, b i ≤ p := fun i ↦ by
    have : (i.val + 1) * p ≤ M * p := Nat.mul_le_mul_right p i.isLt
    exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by nlinarith)
  -- Define `margin := ⌊(ε / 4) * s⌋₊` and middle sub-interval `I_mid k`
  set margin : ℕ := Nat.floor ((ε / 4) * (s : ℝ))
  have hmargin_lo : (ε / 8) * (s : ℝ) ≤ (margin : ℝ) - 1 := by
    have hfl : (ε / 4) * (s : ℝ) - 1 < (margin : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hmargin_hi : (margin : ℝ) ≤ (ε / 4) * (s : ℝ) := Nat.floor_le (by positivity)
  have hmargin_ge20 : 20 ≤ margin := by
    have : (20 : ℝ) ≤ (margin : ℝ) := by linarith [Nat.sub_one_lt_floor ((ε / 4) * (s : ℝ))]
    exact_mod_cast this
  have h2margin_le : 2 * margin ≤ s := by
    have : (2 : ℝ) * (margin : ℝ) ≤ (s : ℝ) := by nlinarith
    exact_mod_cast this
  let I_mid : Fin M → Finset (ZMod p) := fun k ↦
    (Finset.Ico (a k + margin) (b k - margin)).image (fun lam : ℕ ↦ (lam : ZMod p) * d)
  have hImid_sub : ∀ k : Fin M, I_mid k ⊆ progPart p M d k := by
    intro k z hz
    rcases Finset.mem_image.mp hz with ⟨lam, hlam, rfl⟩
    rw [Finset.mem_Ico] at hlam
    dsimp only [a, b] at hlam
    exact Finset.mem_image.mpr ⟨lam, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
  have hA_Imid_ge : ∀ k ∈ T, (ε / 2) * (s : ℝ) ≤ ((A ∩ I_mid k).card : ℝ) := by
    intro k hk
    have hdense : ε * ((progPart p M d k).card : ℝ) ≤ ((A ∩ progPart p M d k).card : ℝ) :=
      (Finset.mem_filter.mp hk).2
    have hsdiff_le : (progPart p M d k \ I_mid k).card ≤ 2 * margin := by
      have hsub : progPart p M d k \ I_mid k ⊆
          ((Finset.Ico (a k) (a k + margin)) ∪ (Finset.Ico (b k - margin) (b k))).image
            (fun lam : ℕ ↦ (lam : ZMod p) * d) := by
        intro z hz
        rcases Finset.mem_sdiff.mp hz with ⟨hzk, hznot⟩
        rcases Finset.mem_image.mp hzk with ⟨lam, hlam, rfl⟩
        rw [Finset.mem_Ico] at hlam
        refine Finset.mem_image.mpr ⟨lam, ?_, rfl⟩
        by_cases h1 : lam < a k + margin
        · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hlam.1, h1⟩)
        · refine Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨?_, hlam.2⟩)
          by_contra hlt; push Not at hlt
          exact hznot (Finset.mem_image.mpr ⟨lam, Finset.mem_Ico.mpr ⟨by omega, hlt⟩, rfl⟩)
      have hcard_ab := hab_bd k
      calc (progPart p M d k \ I_mid k).card
          ≤ (((Finset.Ico (a k) (a k + margin)) ∪ (Finset.Ico (b k - margin) (b k))).image
              (fun lam : ℕ ↦ (lam : ZMod p) * d)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Ico (a k) (a k + margin) ∪ Finset.Ico (b k - margin) (b k)).card :=
            Finset.card_image_le
        _ ≤ (Finset.Ico (a k) (a k + margin)).card + (Finset.Ico (b k - margin) (b k)).card :=
            Finset.card_union_le _ _
        _ = 2 * margin := by rw [Nat.card_Ico, Nat.card_Ico]; omega
    have hsplit : (A ∩ progPart p M d k).card ≤ (A ∩ I_mid k).card + (progPart p M d k \ I_mid k).card := by
      have hsub : A ∩ progPart p M d k ⊆ (A ∩ I_mid k) ∪ (progPart p M d k \ I_mid k) := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzA, hzk⟩
        by_cases hzm : z ∈ I_mid k
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzA, hzm⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzk, hzm⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcard_ge : (s : ℝ) ≤ ((progPart p M d k).card : ℝ) := by
      exact_mod_cast (progPart_card_bounds (by omega : 1 ≤ M) hM_le_p hd k).1
    have h1 : ((A ∩ progPart p M d k).card : ℝ) ≤ ((A ∩ I_mid k).card : ℝ) + (2 * margin : ℝ) := by
      have : (A ∩ progPart p M d k).card ≤ (A ∩ I_mid k).card + 2 * margin := by omega
      exact_mod_cast this
    nlinarith
  -- Key convolution lower bound: if `(i + j) % M = k` or `(i + j + 1) % M = k`, then for every `z ∈ I_mid k`,
  -- at least `margin - 1` elements `x ∈ I_i` satisfy `z - x ∈ I_j`!
  have hconv_pair : ∀ (i j k : Fin M),
      ((i.val + j.val) % M = k.val ∨ (i.val + j.val + 1) % M = k.val) →
      ∀ z ∈ I_mid k,
        margin - 1 ≤ ((progPart p M d i).filter (fun x ↦ z - x ∈ progPart p M d j)).card := by
    intro i j k hmod z hz
    rcases Finset.mem_image.mp hz with ⟨ν, hν, rfl⟩
    rw [Finset.mem_Ico] at hν
    have hbi_bd := hab_bd i
    have hbj_bd := hab_bd j
    have hbk_bd := hab_bd k
    -- Find `target ∈ {ν, ν + p}` such that `a i + a j ≤ target`, `target + margin ≤ b i + b j`, etc.
    have htarget : ∃ target : ℕ, (target : ZMod p) = (ν : ZMod p) ∧
        a i + a j + margin ≤ target ∧ target + margin ≤ b i + b j := by
      rcases hmod with h0 | h1
      · -- `(i + j) % M = k`
        set q := (i.val + j.val) / M
        have hqEq : i.val + j.val = k.val + q * M := by
          have := Nat.div_add_mod (i.val + j.val) M
          rw [h0] at this; dsimp only [q]; linarith
        refine ⟨ν + q * p, by push_cast; simp, ?_, ?_⟩
        · have hsum_a : a i + a j ≤ a k + q * p := by
            have h1 : M * (a i) ≤ i.val * p := Nat.mul_div_le _ _
            have h2 : M * (a j) ≤ j.val * p := Nat.mul_div_le _ _
            have h3 : (k.val + q * M) * p / M = a k + q * p := by
              rw [add_mul, show q * M * p = (q * p) * M by ring,
                Nat.add_mul_div_right _ _ (by omega : 0 < M)]
            have h4 : M * (a i + a j) ≤ (k.val + q * M) * p := by
              rw [← hqEq, add_mul]; nlinarith
            have h5 : a i + a j ≤ (k.val + q * M) * p / M :=
              (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using h4)
            omega
          omega
        · have hsum_b : b k + q * p + s ≤ b i + b j + 1 := by
            have h1 : (i.val + 1) * p < M * (b i + 1) := by
              have := Nat.div_add_mod ((i.val + 1) * p) M
              have := Nat.mod_lt ((i.val + 1) * p) (by omega : 0 < M)
              dsimp only [b]; nlinarith
            have h2 : (j.val + 1) * p < M * (b j + 1) := by
              have := Nat.div_add_mod ((j.val + 1) * p) M
              have := Nat.mod_lt ((j.val + 1) * p) (by omega : 0 < M)
              dsimp only [b]; nlinarith
            have h3 : M * b k ≤ (k.val + 1) * p := Nat.mul_div_le _ _
            have h4 : M * s ≤ p := Nat.mul_div_le _ _
            have h5 : (k.val + 1) * p + q * M * p + p = (i.val + 1) * p + (j.val + 1) * p := by
              have : k.val + q * M + 2 = (i.val + 1) + (j.val + 1) := by omega
              nlinarith
            nlinarith
          omega
      · -- `(i + j + 1) % M = k`
        set q := (i.val + j.val + 1) / M
        have hqEq : i.val + j.val + 1 = k.val + q * M := by
          have := Nat.div_add_mod (i.val + j.val + 1) M
          rw [h1] at this; dsimp only [q]; linarith
        refine ⟨ν + q * p, by push_cast; simp, ?_, ?_⟩
        · have hsum_a : a i + a j + s ≤ a k + q * p + 1 := by
            have h1 : M * a i ≤ i.val * p := Nat.mul_div_le _ _
            have h2 : M * a j ≤ j.val * p := Nat.mul_div_le _ _
            have h3 : M * s ≤ p := Nat.mul_div_le _ _
            have h4 : k.val * p < M * (a k + 1) := by
              have := Nat.div_add_mod (k.val * p) M
              have := Nat.mod_lt (k.val * p) (by omega : 0 < M)
              dsimp only [a]; nlinarith
            have h5 : i.val * p + j.val * p + p = k.val * p + q * M * p := by nlinarith
            nlinarith
          omega
        · have hsum_b : b k + q * p ≤ b i + b j + 1 := by
            have h1 : (i.val + 1) * p < M * (b i + 1) := by
              have := Nat.div_add_mod ((i.val + 1) * p) M
              have := Nat.mod_lt ((i.val + 1) * p) (by omega : 0 < M)
              dsimp only [b]; nlinarith
            have h2 : (j.val + 1) * p < M * (b j + 1) := by
              have := Nat.div_add_mod ((j.val + 1) * p) M
              have := Nat.mod_lt ((j.val + 1) * p) (by omega : 0 < M)
              dsimp only [b]; nlinarith
            have h3 : M * b k ≤ (k.val + 1) * p := Nat.mul_div_le _ _
            have h5 : (k.val + 1) * p + q * M * p = (i.val + 1) * p + (j.val + 1) * p := by nlinarith
            nlinarith
          omega
    rcases htarget with ⟨target, htarget_mod, hlo_t, hhi_t⟩
    let lo := max (a i) (target + 1 - b j)
    let hi := min (b i) (target + 1 - a j)
    have hsub : (Finset.Ico lo hi).image (fun lam : ℕ ↦ (lam : ZMod p) * d) ⊆
        (progPart p M d i).filter (fun x ↦ ((ν : ZMod p) * d) - x ∈ progPart p M d j) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨lam, hlam, rfl⟩
      rw [Finset.mem_Ico] at hlam
      have hlam_lo : a i ≤ lam := le_trans (le_max_left _ _) hlam.1
      have hlam_hi : lam < b i := lt_of_lt_of_le hlam.2 (min_le_left _ _)
      have hlam_lo2 : target + 1 - b j ≤ lam := le_trans (le_max_right _ _) hlam.1
      have hlam_hi2 : lam < target + 1 - a j := lt_of_lt_of_le hlam.2 (min_le_right _ _)
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨lam, Finset.mem_Ico.mpr ⟨hlam_lo, hlam_hi⟩, rfl⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨target - lam, Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩
      · dsimp only [a, b] at hlam_lo2 hlam_hi2 hlo_t hhi_t ⊢; omega
      · dsimp only [a, b] at hlam_lo2 hlam_hi2 hlo_t hhi_t ⊢; omega
      · have hlam_le_t : lam ≤ target := by omega
        rw [Nat.cast_sub hlam_le_t, htarget_mod]; ring
    have hinj : Set.InjOn (fun lam : ℕ ↦ (lam : ZMod p) * d) (Finset.Ico lo hi : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      simp only [Finset.mem_coe, Finset.mem_Ico] at hx hy
      have hx_lt : x < p := lt_of_lt_of_le (lt_of_lt_of_le hx.2 (min_le_left _ _)) (hb_le_p i)
      have hy_lt : y < p := lt_of_lt_of_le (lt_of_lt_of_le hy.2 (min_le_left _ _)) (hb_le_p i)
      have hsub0 : ((x : ZMod p) - (y : ZMod p)) * d = 0 := by rw [sub_mul, hxy, sub_self]
      have hcast : (x : ZMod p) = (y : ZMod p) := sub_eq_zero.mp ((mul_eq_zero.mp hsub0).resolve_right hd)
      have hv := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt hx_lt, ZMod.val_natCast_of_lt hy_lt] at hv
    have hcard_ge := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico] at hcard_ge
    have hlen_ge : margin - 1 ≤ hi - lo := by
      dsimp only [lo, hi]; omega
    omega
  -- Define `goodIdx k := {i ∈ T | ∃ j ∈ T, (i + j) % M = k ∨ (i + j + 1) % M = k}`
  -- and `T_bad := {k ∈ T | α * M / 2 ≤ (goodIdx k).card}`
  let goodIdx : Fin M → Finset (Fin M) := fun k ↦
    T.filter (fun i ↦ ∃ j ∈ T, (i.val + j.val) % M = k.val ∨ (i.val + j.val + 1) % M = k.val)
  let T_bad : Finset (Fin M) := T.filter (fun k ↦ (α / 2) * (M : ℝ) ≤ ((goodIdx k).card : ℝ))
  -- For every `k ∈ T_bad` and `z ∈ A ∩ I_mid k`, `z ∈ B`!
  let B := Finset.univ.filter (fun n : ZMod p ↦
    ε₂ * (p : ℝ) ≤ ((A'.filter (fun x ↦ n - x ∈ A')).card : ℝ) ∧
    (A.filter (fun x ↦ n - x ∈ A)).card = 0)
  have hTbad_sub_B : T_bad.biUnion (fun k ↦ A ∩ I_mid k) ⊆ B := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨k, hkBad, hzAImid⟩
    rcases Finset.mem_inter.mp hzAImid with ⟨hzA, hzMid⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_, ?_⟩
    · -- Lower bound `(A'.filter (fun x ↦ z - x ∈ A')).card`
      have hconv_lb : ∑ i ∈ goodIdx k, (margin - 1) ≤ (A'.filter (fun x ↦ z - x ∈ A')).card := by
        let fib : Fin M → Finset (ZMod p) := fun i ↦
          (progPart p M d i).filter (fun x ↦ z - x ∈ A')
        have hdisj : (goodIdx k : Set (Fin M)).PairwiseDisjoint fib := by
          intro i₁ _ i₂ _ hne
          change Disjoint (fib i₁) (fib i₂)
          exact (progPart_pairwiseDisjoint (by omega : 1 ≤ M) hd
            (Finset.mem_univ i₁) (Finset.mem_univ i₂) hne).mono
            (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hsub_A' : (goodIdx k).biUnion fib ⊆ A'.filter (fun x ↦ z - x ∈ A') := by
          intro x hx
          rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxfib⟩
          rcases Finset.mem_filter.mp hxfib with ⟨hxi, hzxi⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, (Finset.mem_filter.mp hi).1, hxi⟩, hzxi⟩
        calc ∑ i ∈ goodIdx k, (margin - 1)
            ≤ ∑ i ∈ goodIdx k, (fib i).card := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              rcases (Finset.mem_filter.mp hi).2 with ⟨j, hjT, hmod⟩
              have hsub_j : (progPart p M d i).filter (fun x ↦ z - x ∈ progPart p M d j) ⊆ fib i := by
                intro x hx
                rcases Finset.mem_filter.mp hx with ⟨hxi, hzxj⟩
                exact Finset.mem_filter.mpr ⟨hxi, Finset.mem_biUnion.mpr ⟨j, hjT, hzxj⟩⟩
              exact (hconv_pair i j k hmod z hzMid).trans (Finset.card_le_card hsub_j)
          _ = ((goodIdx k).biUnion fib).card := (Finset.card_biUnion hdisj).symm
          _ ≤ (A'.filter (fun x ↦ z - x ∈ A')).card := Finset.card_le_card hsub_A'
      simp only [Finset.sum_const, smul_eq_mul] at hconv_lb
      have hconvR : ((goodIdx k).card : ℝ) * ((margin - 1 : ℕ) : ℝ) ≤
          ((A'.filter (fun x ↦ z - x ∈ A')).card : ℝ) := by exact_mod_cast hconv_lb
      have hgk_ge : (α / 2) * (M : ℝ) ≤ ((goodIdx k).card : ℝ) := (Finset.mem_filter.mp hkBad).2
      have hm1 : (ε / 8) * (s : ℝ) ≤ ((margin - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ margin)]; push_cast; exact hmargin_lo
      have hMs_ge : (p : ℝ) / 2 ≤ (M : ℝ) * (s : ℝ) := by
        have h1 : p ≤ M * (s + 1) := by
          have := Nat.div_add_mod p M; have := Nat.mod_lt p (by omega : 0 < M); dsimp only [s]; nlinarith
        have h2 : M ≤ M * s := by nlinarith
        have h3 : p ≤ 2 * (M * s) := by nlinarith
        have h3R : (p : ℝ) ≤ 2 * ((M : ℝ) * (s : ℝ)) := by exact_mod_cast h3
        linarith
      calc ε₂ * (p : ℝ)
          = (α / 2) * (ε / 8) * ((p : ℝ) / 2) := by dsimp only [α, ε₂]; ring
        _ ≤ (α / 2) * (ε / 8) * ((M : ℝ) * (s : ℝ)) := by gcongr
        _ = ((α / 2) * (M : ℝ)) * ((ε / 8) * (s : ℝ)) := by ring
        _ ≤ ((goodIdx k).card : ℝ) * ((margin - 1 : ℕ) : ℝ) := by gcongr
        _ ≤ ((A'.filter (fun x ↦ z - x ∈ A')).card : ℝ) := hconvR
    · -- `(A.filter (fun x ↦ z - x ∈ A)).card = 0` since `A` is sum-free in `ZMod p`!
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hxA hzxA
      exact hAsf x hxA (z - x) hzxA (by simpa using hzA)
  -- Deduce `|T_bad| ≤ (4 * ε₃ / ε) * M`
  have hTbad_card : (T_bad.card : ℝ) ≤ (4 * ε₃ / ε) * (M : ℝ) := by
    have hdisj : (T_bad : Set (Fin M)).PairwiseDisjoint (fun k ↦ A ∩ I_mid k) := by
      intro k₁ _ k₂ _ hne
      change Disjoint (A ∩ I_mid k₁) (A ∩ I_mid k₂)
      exact (progPart_pairwiseDisjoint (by omega : 1 ≤ M) hd
        (Finset.mem_univ k₁) (Finset.mem_univ k₂) hne).mono
        (Finset.inter_subset_right.trans (hImid_sub k₁))
        (Finset.inter_subset_right.trans (hImid_sub k₂))
    have hsum_le_B : ∑ k ∈ T_bad, ((A ∩ I_mid k).card : ℝ) ≤ (B.card : ℝ) := by
      rw [← Nat.cast_sum, ← Finset.card_biUnion hdisj]
      exact_mod_cast Finset.card_le_card hTbad_sub_B
    have hlb : (T_bad.card : ℝ) * ((ε / 2) * (s : ℝ)) ≤ (B.card : ℝ) := by
      calc (T_bad.card : ℝ) * ((ε / 2) * (s : ℝ))
          = ∑ _k ∈ T_bad, (ε / 2) * (s : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ T_bad, ((A ∩ I_mid k).card : ℝ) :=
            Finset.sum_le_sum fun k hk ↦ hA_Imid_ge k (Finset.mem_filter.mp hk).1
        _ ≤ (B.card : ℝ) := hsum_le_B
    have hMs_ge : (p : ℝ) / 2 ≤ (M : ℝ) * (s : ℝ) := by
      have h1 : p ≤ M * (s + 1) := by
        have := Nat.div_add_mod p M; have := Nat.mod_lt p (by omega : 0 < M); dsimp only [s]; nlinarith
      have h2 : p ≤ 2 * (M * s) := by nlinarith
      have h2R : (p : ℝ) ≤ 2 * ((M : ℝ) * (s : ℝ)) := by exact_mod_cast h2
      linarith
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hstep : (T_bad.card : ℝ) * (ε * (p : ℝ)) ≤ 4 * ε₃ * (p : ℝ) * (M : ℝ) := by
      have hB : (B.card : ℝ) ≤ ε₃ * (p : ℝ) := hprop3
      have hp_le2Ms : (p : ℝ) ≤ 2 * ((M : ℝ) * (s : ℝ)) := by linarith only [hMs_ge]
      calc (T_bad.card : ℝ) * (ε * (p : ℝ))
          = (T_bad.card : ℝ) * ε * (p : ℝ) := by ring
        _ ≤ (T_bad.card : ℝ) * ε * (2 * ((M : ℝ) * (s : ℝ))) :=
            mul_le_mul_of_nonneg_left hp_le2Ms (by positivity)
        _ = 4 * (M : ℝ) * ((T_bad.card : ℝ) * ((ε / 2) * (s : ℝ))) := by ring
        _ ≤ 4 * (M : ℝ) * (B.card : ℝ) := mul_le_mul_of_nonneg_left hlb (by positivity)
        _ ≤ 4 * (M : ℝ) * (ε₃ * (p : ℝ)) := mul_le_mul_of_nonneg_left hB (by positivity)
        _ = 4 * ε₃ * (p : ℝ) * (M : ℝ) := by ring
    rw [div_mul_eq_mul_div, le_div_iff₀ hε0]
    exact le_of_mul_le_mul_right
      (show (T_bad.card : ℝ) * ε * (p : ℝ) ≤ (4 * ε₃ * (M : ℝ)) * (p : ℝ) by linarith only [hstep]) hp_pos
  -- Now count ALL triples `(x, y, z) ∈ zmodTriples A'`!
  -- Partition `zmodTriples A'` by:
  -- (1) `z ∈ progPart k` with `k ∈ T_bad`: at most `|T_bad| * (s + 1) * p`
  -- (2) `x ∈ I_i, y ∈ I_j, z ∈ I_k` with `k ∈ T \ T_bad` and `(i + j) % M = k ∨ (i + j + 1) % M = k`:
  --     for each `k ∈ T \ T_bad`, at most `2 * |goodIdx k| < α * M` pairs `(i, j)`, each contributing `≤ (s + 1)^2`
  -- (3) Boundary triples (`x ∈ I_i, y ∈ I_j, z ∈ I_k` with `(i + j) % M ≠ k ∧ (i + j + 1) % M ≠ k`):
  --     forces `lam_x = a i` and `lam_y = a j`, so at most `1` triple per `(i, j) ∈ T × T`, total `≤ M^2`!
  let tripBad := (zmodTriples A').filter (fun t ↦ ∃ k ∈ T_bad, t.2.2 ∈ progPart p M d k)
  let tripGood := (zmodTriples A').filter (fun t ↦
    ∃ i ∈ T, ∃ j ∈ T, ∃ k ∈ T \ T_bad,
      t.1 ∈ progPart p M d i ∧ t.2.1 ∈ progPart p M d j ∧ t.2.2 ∈ progPart p M d k ∧
      ((i.val + j.val) % M = k.val ∨ (i.val + j.val + 1) % M = k.val))
  let tripBdy := (zmodTriples A').filter (fun t ↦
    ∃ i ∈ T, ∃ j ∈ T, t.1 = (a i : ZMod p) * d ∧ t.2.1 = (a j : ZMod p) * d)
  have hcover : zmodTriples A' ⊆ tripBad ∪ tripGood ∪ tripBdy := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨hprod, hsum⟩
    rcases Finset.mem_product.mp hprod with ⟨ht1, ht23⟩
    rcases Finset.mem_product.mp ht23 with ⟨ht2, ht3⟩
    rcases Finset.mem_biUnion.mp ht1 with ⟨i, hiT, hti⟩
    rcases Finset.mem_biUnion.mp ht2 with ⟨j, hjT, htj⟩
    rcases Finset.mem_biUnion.mp ht3 with ⟨k, hkT, htk⟩
    by_cases hkB : k ∈ T_bad
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨ht, ⟨k, hkB, htk⟩⟩))
    · by_cases hmod : (i.val + j.val) % M = k.val ∨ (i.val + j.val + 1) % M = k.val
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨ht, ⟨i, hiT, j, hjT, k, Finset.mem_sdiff.mpr ⟨hkT, hkB⟩,
            hti, htj, htk, hmod⟩⟩))
      · -- Must be the unique boundary point `lam1 = a i, lam2 = a j`!
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, i, hiT, j, hjT, ?_⟩)
        rcases Finset.mem_image.mp hti with ⟨l1, hl1, hl1Eq⟩
        rcases Finset.mem_image.mp htj with ⟨l2, hl2, hl2Eq⟩
        rcases Finset.mem_image.mp htk with ⟨l3, hl3, hl3Eq⟩
        rw [Finset.mem_Ico] at hl1 hl2 hl3
        -- Show `l1 = a i` and `l2 = a j` by ruling out `l1 + l2 ≥ (i + j) * p / M`!
        have hlt_p1 : l1 < p := lt_of_lt_of_le hl1.2 (hb_le_p i)
        have hlt_p2 : l2 < p := lt_of_lt_of_le hl2.2 (hb_le_p j)
        have hlt_p3 : l3 < p := lt_of_lt_of_le hl3.2 (hb_le_p k)
        have hmodp : ((l1 + l2 : ℕ) : ZMod p) = (l3 : ZMod p) := by
          have h1 : (((l1 + l2 : ℕ) : ZMod p) - (l3 : ZMod p)) * d = 0 := by
            push_cast; rw [sub_mul, add_mul, hl1Eq, hl2Eq, hl3Eq, hsum, sub_self]
          exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hd)
        have hl12_eq : l1 + l2 = l3 ∨ l1 + l2 = l3 + p := by
          have hv := congrArg ZMod.val hmodp
          rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hlt_p3] at hv
          have hdiv := Nat.div_add_mod (l1 + l2) p
          have hqlt : (l1 + l2) / p ≤ 1 := by
            have h2p : l1 + l2 < 2 * p := by omega
            exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.Prime.pos (Fact.out : p.Prime))).mpr
              (by simpa [mul_comm] using h2p))
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hqlt with hq | hq
          · left; rw [hq, mul_zero, zero_add] at hdiv; omega
          · right; rw [hq, mul_one] at hdiv; omega
        -- Check `(i + j) * p / M - 1 ≤ a i + a j` and `b i + b j ≤ (i + j + 2) * p / M`
        have hlow_ij : (i.val + j.val) * p / M ≤ a i + a j + 1 := by
          have h1 : i.val * p < M * (a i + 1) := by
            have := Nat.div_add_mod (i.val * p) M; have := Nat.mod_lt (i.val * p) (by omega : 0 < M); dsimp only [a]; nlinarith
          have h2 : j.val * p < M * (a j + 1) := by
            have := Nat.div_add_mod (j.val * p) M; have := Nat.mod_lt (j.val * p) (by omega : 0 < M); dsimp only [a]; nlinarith
          have h3 : M * ((i.val + j.val) * p / M) ≤ (i.val + j.val) * p := Nat.mul_div_le _ _
          have : (i.val + j.val) * p = i.val * p + j.val * p := add_mul _ _ _
          nlinarith
        have hhigh_ij : b i + b j ≤ (i.val + j.val + 2) * p / M := by
          have h1 : M * b i ≤ (i.val + 1) * p := Nat.mul_div_le _ _
          have h2 : M * b j ≤ (j.val + 1) * p := Nat.mul_div_le _ _
          have h3 : M * (b i + b j) ≤ (i.val + j.val + 2) * p := by nlinarith
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using h3)
        -- If `l1 + l2 ≥ (i + j) * p / M`, then `k` MUST satisfy `(i + j) % M = k ∨ (i + j + 1) % M = k`!
        have hforce : l1 + l2 < (i.val + j.val) * p / M := by
          by_contra hge; push Not at hge
          apply hmod
          have hmono : ∀ u v : ℕ, u * p / M < v * p / M → u < v := fun u v huv ↦ by
            by_contra h; push Not at h
            exact Nat.not_le.mpr huv (Nat.div_le_div_right (Nat.mul_le_mul_right p h))
          dsimp only [a, b] at hlow_ij hhigh_ij
          rcases hl12_eq with hEq0 | hEq1
          · have hlt1 : k.val < i.val + j.val + 2 := hmono _ _ (by omega)
            have hlt2 : i.val + j.val < k.val + 1 := hmono _ _ (by omega)
            have hcase : i.val + j.val = k.val ∨ i.val + j.val + 1 = k.val := by omega
            rcases hcase with h0 | h1
            · left; rw [h0, Nat.mod_eq_of_lt k.isLt]
            · right; rw [h1, Nat.mod_eq_of_lt k.isLt]
          · have h_ak_p : k.val * p / M + p = (k.val + M) * p / M := by
              conv_rhs => rw [add_mul, Nat.add_mul_div_left _ _ (by omega : 0 < M)]
            have h_bk_p : (k.val + 1) * p / M + p = (k.val + 1 + M) * p / M := by
              conv_rhs => rw [add_mul, Nat.add_mul_div_left _ _ (by omega : 0 < M)]
            have hlt1 : k.val + M < i.val + j.val + 2 := hmono _ _ (by omega)
            have hlt2 : i.val + j.val < k.val + 1 + M := hmono _ _ (by omega)
            have hcase : i.val + j.val = k.val + M ∨ i.val + j.val + 1 = k.val + M := by omega
            rcases hcase with h0 | h1
            · left; rw [h0, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
            · right; rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
        dsimp only [a] at hlow_ij ⊢
        have hl1_eq : l1 = i.val * p / M := by omega
        have hl2_eq : l2 = j.val * p / M := by omega
        exact ⟨hl1_eq ▸ hl1Eq.symm, hl2_eq ▸ hl2Eq.symm⟩
  -- Bound each of the 3 pieces!
  have hBad_card : (tripBad.card : ℝ) ≤ (T_bad.card : ℝ) * ((s + 1 : ℕ) : ℝ) * (p : ℝ) := by
    have hsub : tripBad ⊆ T_bad.biUnion (fun k ↦
        (Finset.univ ×ˢ progPart p M d k).image (fun q : ZMod p × ZMod p ↦ (q.1, q.2 - q.1, q.2))) := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htTri, k, hkB, htk⟩
      have hsum := (Finset.mem_filter.mp htTri).2
      refine Finset.mem_biUnion.mpr ⟨k, hkB, Finset.mem_image.mpr
        ⟨(t.1, t.2.2), Finset.mem_product.mpr ⟨Finset.mem_univ _, htk⟩, ?_⟩⟩
      ext
      · rfl
      · dsimp; rw [← hsum]; abel
      · rfl
    have hnat : tripBad.card ≤ T_bad.card * ((s + 1) * p) := by
      calc tripBad.card
          ≤ (T_bad.biUnion (fun k ↦ (Finset.univ ×ˢ progPart p M d k).image
              (fun q : ZMod p × ZMod p ↦ (q.1, q.2 - q.1, q.2)))).card := Finset.card_le_card hsub
        _ ≤ ∑ k ∈ T_bad, ((Finset.univ ×ˢ progPart p M d k).image
              (fun q : ZMod p × ZMod p ↦ (q.1, q.2 - q.1, q.2))).card := Finset.card_biUnion_le
        _ ≤ ∑ k ∈ T_bad, (Finset.univ ×ˢ progPart p M d k).card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
        _ ≤ ∑ _k ∈ T_bad, (s + 1) * p := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [Finset.card_product, Finset.card_univ, ZMod.card, mul_comm]
            exact Nat.mul_le_mul_right p (progPart_card_bounds (by omega : 1 ≤ M) hM_le_p hd k).2
        _ = T_bad.card * ((s + 1) * p) := by rw [Finset.sum_const, smul_eq_mul]
    have hR : (tripBad.card : ℝ) ≤ (T_bad.card : ℝ) * (((s + 1 : ℕ) : ℝ) * (p : ℝ)) := by exact_mod_cast hnat
    linarith
  have hGood_card : (tripGood.card : ℝ) ≤ α * (M : ℝ) ^ 2 * ((s + 1 : ℕ) : ℝ) ^ 2 := by
    let pairsOf : Fin M → Finset (Fin M × Fin M) := fun k ↦
      (T ×ˢ T).filter (fun p_ij ↦ (p_ij.1.val + p_ij.2.val) % M = k.val ∨
        (p_ij.1.val + p_ij.2.val + 1) % M = k.val)
    have hpairs_le : ∀ k ∈ T \ T_bad, ((pairsOf k).card : ℝ) ≤ α * (M : ℝ) := by
      intro k hk
      have hnotB : k ∉ T_bad := (Finset.mem_sdiff.mp hk).2
      have hgk_lt : ((goodIdx k).card : ℝ) < (α / 2) * (M : ℝ) := by
        by_contra hge; push Not at hge
        exact hnotB (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hk).1, hge⟩)
      -- Each `i ∈ goodIdx k` has at most 2 `j : Fin M` with `(i + j) % M = k ∨ (i + j + 1) % M = k`
      have h2le : (pairsOf k).card ≤ 2 * (goodIdx k).card := by
        let fib : Fin M → Finset (Fin M × Fin M) := fun i ↦
          (pairsOf k).filter (fun p_ij ↦ p_ij.1 = i)
        have hsub_p : pairsOf k ⊆ (goodIdx k).biUnion fib := by
          intro p_ij hpij
          rcases Finset.mem_filter.mp hpij with ⟨hTT, hmod⟩
          rcases Finset.mem_product.mp hTT with ⟨hiT, hjT⟩
          exact Finset.mem_biUnion.mpr ⟨p_ij.1,
            Finset.mem_filter.mpr ⟨hiT, ⟨p_ij.2, hjT, hmod⟩⟩,
            Finset.mem_filter.mpr ⟨hpij, rfl⟩⟩
        have hfib2 : ∀ i ∈ goodIdx k, (fib i).card ≤ 2 := by
          intro i _
          let j0 : Fin M := ⟨(k.val + M - i.val) % M, Nat.mod_lt _ (by omega)⟩
          let j1 : Fin M := ⟨(k.val + 2 * M - i.val - 1) % M, Nat.mod_lt _ (by omega)⟩
          have hsub2 : fib i ⊆ {(i, j0), (i, j1)} := by
            intro q hq
            rcases Finset.mem_filter.mp hq with ⟨hqP, hq1⟩
            rcases Finset.mem_filter.mp hqP with ⟨_, hmod⟩
            simp only [Finset.mem_insert, Finset.mem_singleton]
            have hqi : q.1 = i := hq1
            rcases hmod with h0 | h1
            · left; refine Prod.ext hqi (Fin.ext ?_)
              dsimp only [j0]
              have hmod0 : (i.val + q.2.val) % M = k.val := hqi ▸ h0
              have hi_lt := i.isLt; have hj_lt := q.2.isLt; have hk_lt := k.isLt
              have hdiv := Nat.div_add_mod (i.val + q.2.val) M
              have hqlt : (i.val + q.2.val) / M ≤ 1 :=
                Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < M)).mpr (by omega))
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hqlt with hd0 | hd1
              · rw [hd0, mul_zero, zero_add] at hdiv
                have : k.val + M - i.val = q.2.val + M := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
              · rw [hd1, mul_one] at hdiv
                have : k.val + M - i.val = q.2.val := by omega
                rw [this, Nat.mod_eq_of_lt hj_lt]
            · right; refine Prod.ext hqi (Fin.ext ?_)
              dsimp only [j1]
              have hmod1 : (i.val + q.2.val + 1) % M = k.val := hqi ▸ h1
              have hi_lt := i.isLt; have hj_lt := q.2.isLt; have hk_lt := k.isLt
              have hdiv := Nat.div_add_mod (i.val + q.2.val + 1) M
              have hqlt : (i.val + q.2.val + 1) / M ≤ 1 :=
                Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < M)).mpr (by omega))
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hqlt with hd0 | hd1
              · rw [hd0, mul_zero, zero_add] at hdiv
                have : k.val + 2 * M - i.val - 1 = q.2.val + 2 * M := by omega
                rw [this, show q.2.val + 2 * M = q.2.val + M * 2 by ring,
                  Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj_lt]
              · rw [hd1, mul_one] at hdiv
                have : k.val + 2 * M - i.val - 1 = q.2.val + M := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
          exact (Finset.card_le_card hsub2).trans (Finset.card_insert_le _ _)
        calc (pairsOf k).card ≤ ((goodIdx k).biUnion fib).card := Finset.card_le_card hsub_p
          _ ≤ ∑ i ∈ goodIdx k, (fib i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ goodIdx k, 2 := Finset.sum_le_sum hfib2
          _ = 2 * (goodIdx k).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have h2R : ((pairsOf k).card : ℝ) ≤ 2 * ((goodIdx k).card : ℝ) := by exact_mod_cast h2le
      linarith
    have hsubG : tripGood ⊆ (T \ T_bad).biUnion (fun k ↦ (pairsOf k).biUnion (fun p_ij ↦
        (progPart p M d p_ij.1 ×ˢ progPart p M d p_ij.2).image
          (fun xy : ZMod p × ZMod p ↦ (xy.1, xy.2, xy.1 + xy.2)))) := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htTri, i, hiT, j, hjT, k, hkG, hti, htj, _, hmod⟩
      have hsum := (Finset.mem_filter.mp htTri).2
      refine Finset.mem_biUnion.mpr ⟨k, hkG, Finset.mem_biUnion.mpr
        ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hiT, hjT⟩, hmod⟩,
         Finset.mem_image.mpr ⟨(t.1, t.2.1), Finset.mem_product.mpr ⟨hti, htj⟩, ?_⟩⟩⟩
      ext
      · rfl
      · rfl
      · exact hsum
    have hcardG : (tripGood.card : ℝ) ≤
        ∑ k ∈ T \ T_bad, ((pairsOf k).card : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2 := by
      rw [← Finset.sum_mul, ← Nat.cast_sum]
      have hnat : tripGood.card ≤ (∑ k ∈ T \ T_bad, (pairsOf k).card) * (s + 1) ^ 2 := by
        calc tripGood.card
            ≤ ((T \ T_bad).biUnion (fun k ↦ (pairsOf k).biUnion (fun p_ij ↦
                (progPart p M d p_ij.1 ×ˢ progPart p M d p_ij.2).image
                  (fun xy : ZMod p × ZMod p ↦ (xy.1, xy.2, xy.1 + xy.2))))).card :=
              Finset.card_le_card hsubG
          _ ≤ ∑ k ∈ T \ T_bad, ((pairsOf k).biUnion (fun p_ij ↦
                (progPart p M d p_ij.1 ×ˢ progPart p M d p_ij.2).image
                  (fun xy : ZMod p × ZMod p ↦ (xy.1, xy.2, xy.1 + xy.2)))).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ k ∈ T \ T_bad, ∑ p_ij ∈ pairsOf k,
                ((progPart p M d p_ij.1 ×ˢ progPart p M d p_ij.2).image
                  (fun xy : ZMod p × ZMod p ↦ (xy.1, xy.2, xy.1 + xy.2))).card :=
              Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
          _ ≤ ∑ k ∈ T \ T_bad, ∑ _p_ij ∈ pairsOf k, (s + 1) ^ 2 := by
              refine Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun p_ij _ ↦ ?_
              refine Finset.card_image_le.trans ?_
              rw [Finset.card_product, sq]
              exact Nat.mul_le_mul
                (progPart_card_bounds (by omega : 1 ≤ M) hM_le_p hd p_ij.1).2
                (progPart_card_bounds (by omega : 1 ≤ M) hM_le_p hd p_ij.2).2
          _ = ∑ k ∈ T \ T_bad, (pairsOf k).card * (s + 1) ^ 2 := by
              refine Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_const, smul_eq_mul]
          _ = (∑ k ∈ T \ T_bad, (pairsOf k).card) * (s + 1) ^ 2 := (Finset.sum_mul _ _ _).symm
      exact_mod_cast hnat
    calc (tripGood.card : ℝ)
        ≤ ∑ k ∈ T \ T_bad, ((pairsOf k).card : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2 := hcardG
      _ ≤ ∑ _k ∈ T \ T_bad, (α * (M : ℝ)) * ((s + 1 : ℕ) : ℝ) ^ 2 :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (hpairs_le k hk) (by positivity)
      _ = ((T \ T_bad).card : ℝ) * (α * (M : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * (α * (M : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2) := by
          gcongr
          have : (T \ T_bad).card ≤ M := by simpa using Finset.card_le_univ (T \ T_bad)
          exact_mod_cast this
      _ = α * (M : ℝ) ^ 2 * ((s + 1 : ℕ) : ℝ) ^ 2 := by ring
  have hBdy_card : (tripBdy.card : ℝ) ≤ (M : ℝ) ^ 2 := by
    have hsubB : tripBdy ⊆ (T ×ˢ T).image (fun p_ij : Fin M × Fin M ↦
        ((a p_ij.1 : ZMod p) * d, (a p_ij.2 : ZMod p) * d,
         (a p_ij.1 : ZMod p) * d + (a p_ij.2 : ZMod p) * d)) := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htTri, i, hiT, j, hjT, h1, h2⟩
      have hsum := (Finset.mem_filter.mp htTri).2
      refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hiT, hjT⟩, ?_⟩
      ext
      · exact h1.symm
      · exact h2.symm
      · rw [← hsum, h1, h2]
    have hnat : tripBdy.card ≤ M ^ 2 := by
      calc tripBdy.card ≤ ((T ×ˢ T).image _).card := Finset.card_le_card hsubB
        _ ≤ (T ×ˢ T).card := Finset.card_image_le
        _ = T.card * T.card := Finset.card_product _ _
        _ ≤ M * M := Nat.mul_le_mul (by simpa using Finset.card_le_univ T) (by simpa using Finset.card_le_univ T)
        _ = M ^ 2 := (sq M).symm
    exact_mod_cast hnat
  -- Combine all 3 pieces!
  have htot : ((zmodTriples A').card : ℝ) ≤
      (tripBad.card : ℝ) + (tripGood.card : ℝ) + (tripBdy.card : ℝ) := by
    have h1 : (zmodTriples A').card ≤ tripBad.card + tripGood.card + tripBdy.card := by
      calc (zmodTriples A').card
          ≤ (tripBad ∪ tripGood ∪ tripBdy).card := Finset.card_le_card hcover
        _ ≤ (tripBad ∪ tripGood).card + tripBdy.card := Finset.card_union_le _ _
        _ ≤ tripBad.card + tripGood.card + tripBdy.card := by gcongr; exact Finset.card_union_le _ _
    exact_mod_cast h1
  have hMs1 : (M : ℝ) * ((s + 1 : ℕ) : ℝ) ≤ (101 / 100 : ℝ) * (p : ℝ) := by
    have h1 : (M : ℝ) * (s : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.mul_div_le p M
    have h2 : (M : ℝ) ≤ (p : ℝ) / 100 := by nlinarith
    push_cast
    nlinarith
  have hBad_final : (tripBad.card : ℝ) ≤ (404 / 1200 : ℝ) * ε * (p : ℝ) ^ 2 := by
    have h1 : (4 * ε₃ / ε) = ε / 3 := by dsimp only [ε₃]; field_simp [hε0.ne']; ring
    calc (tripBad.card : ℝ)
        ≤ (T_bad.card : ℝ) * ((s + 1 : ℕ) : ℝ) * (p : ℝ) := hBad_card
      _ ≤ ((4 * ε₃ / ε) * (M : ℝ)) * ((s + 1 : ℕ) : ℝ) * (p : ℝ) := by gcongr
      _ = (ε / 3) * ((M : ℝ) * ((s + 1 : ℕ) : ℝ)) * (p : ℝ) := by rw [h1]; ring
      _ ≤ (ε / 3) * ((101 / 100 : ℝ) * (p : ℝ)) * (p : ℝ) := by gcongr
      _ = (404 / 1200 : ℝ) * ε * (p : ℝ) ^ 2 := by ring
  have hGood_final : (tripGood.card : ℝ) ≤ (10201 / 60000 : ℝ) * ε * (p : ℝ) ^ 2 := by
    calc (tripGood.card : ℝ)
        ≤ α * (M : ℝ) ^ 2 * ((s + 1 : ℕ) : ℝ) ^ 2 := hGood_card
      _ = (ε / 6) * ((M : ℝ) * ((s + 1 : ℕ) : ℝ)) ^ 2 := by dsimp only [α]; ring
      _ ≤ (ε / 6) * ((101 / 100 : ℝ) * (p : ℝ)) ^ 2 := by
          gcongr
      _ = (10201 / 60000 : ℝ) * ε * (p : ℝ) ^ 2 := by ring
  have hBdy_final : (tripBdy.card : ℝ) ≤ (1 / 10000 : ℝ) * ε * (p : ℝ) ^ 2 := by
    have hM_le : (M : ℝ) ≤ (ε / 100) * (p : ℝ) := by linarith
    have hsq : (M : ℝ) ^ 2 ≤ ((ε / 100) * (p : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_le 2
    nlinarith [sq_nonneg (p : ℝ)]
  nlinarith [sq_nonneg (p : ℝ)]

/-- Proposition 5 of Green (2004) via Dirichlet pigeonhole on `ZMod p`:
for any fixed `L ≥ 1` and `δ > 0`, as soon as `(8 * L / δ^(1/2) + 2) ^ ⌊1 / δ^2⌋ < p`,
EVERY subset `A ⊆ ZMod p` admits a good length `d : ZMod p`. -/
lemma prop5_exists_good_length {p L : ℕ} [Fact p.Prime] (hL1 : 1 ≤ L)
    {δ : ℝ} (hδ : 0 < δ)
    (hp_large : (8 * (L : ℝ) / δ ^ ((1 : ℝ) / 2) + 2) ^ (Nat.floor (1 / δ ^ 2)) < (p : ℝ))
    (A : Finset (ZMod p)) :
    ∃ d : ZMod p, IsGoodLength A L δ d := by
  have : NeZero p := ⟨Nat.Prime.ne_zero Fact.out⟩
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)
  let R : Finset (ZMod p) := Finset.univ.filter (fun r ↦ r ≠ 0 ∧ δ * (p : ℝ) ≤ ‖fhat (zind A) r‖)
  -- Parseval gives `|R| ≤ ⌊1 / δ^2⌋`
  have hR_card : R.card ≤ Nat.floor (1 / δ ^ 2) := by
    have h1 : (R.card : ℝ) * (δ * (p : ℝ)) ^ 2 ≤ (p : ℝ) ^ 2 := by
      have hA_le : (A.card : ℝ) ≤ (p : ℝ) := by
        have : A.card ≤ p := by simpa [ZMod.card] using Finset.card_le_univ A
        exact_mod_cast this
      calc (R.card : ℝ) * (δ * (p : ℝ)) ^ 2
          = ∑ _r ∈ R, (δ * (p : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r ∈ R, ‖fhat (zind A) r‖ ^ 2 :=
            Finset.sum_le_sum fun r hr ↦ pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hr).2.2 2
        _ ≤ ∑ r : ZMod p, ‖fhat (zind A) r‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ by positivity)
        _ = (A.card : ℝ) * (p : ℝ) := parseval_zind A
        _ ≤ (p : ℝ) * (p : ℝ) := by gcongr
        _ = (p : ℝ) ^ 2 := (sq _).symm
    have h2 : (R.card : ℝ) ≤ 1 / δ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : (R.card : ℝ) * δ ^ 2 * (p : ℝ) ^ 2 ≤ 1 * (p : ℝ) ^ 2 := by linarith
      exact le_of_mul_le_mul_right this (by positivity)
    exact Nat.le_floor h2
  -- Define denominator `q r := ⌈4 * L * (‖fhat A r‖ / (δ * p))^(1/2)⌉₊`
  let q : ZMod p → ℕ := fun r ↦
    Nat.ceil (4 * (L : ℝ) * (‖fhat (zind A) r‖ / (δ * (p : ℝ))) ^ ((1 : ℝ) / 2))
  have hq_pos : ∀ r ∈ R, 0 < q r := by
    intro r hr
    have hbig := (Finset.mem_filter.mp hr).2.2
    have hrat : (1 : ℝ) ≤ ‖fhat (zind A) r‖ / (δ * (p : ℝ)) :=
      (one_le_div (by positivity)).mpr hbig
    have hsqrt : (1 : ℝ) ≤ (‖fhat (zind A) r‖ / (δ * (p : ℝ))) ^ ((1 : ℝ) / 2) :=
      Real.one_le_rpow hrat (by norm_num)
    have hLpos : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    have : (0 : ℝ) < 4 * (L : ℝ) * (‖fhat (zind A) r‖ / (δ * (p : ℝ))) ^ ((1 : ℝ) / 2) := by positivity
    exact Nat.ceil_pos.mpr this
  have hq_le : ∀ r ∈ R, (q r : ℝ) ≤ 8 * (L : ℝ) / δ ^ ((1 : ℝ) / 2) + 2 := by
    intro r _
    have hf_le_p : ‖fhat (zind A) r‖ ≤ (p : ℝ) := by
      unfold fhat
      calc ‖∑ x : ZMod p, zind A x * ep p (r * x)‖
          ≤ ∑ x : ZMod p, ‖zind A x * ep p (r * x)‖ := norm_sum_le _ _
        _ ≤ ∑ _x : ZMod p, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            rw [norm_mul, norm_ep, mul_one]
            unfold zind; split_ifs <;> simp
        _ = (p : ℝ) := by simp [ZMod.card]
    have hrat_le : ‖fhat (zind A) r‖ / (δ * (p : ℝ)) ≤ 1 / δ := by
      rw [div_le_div_iff₀ (by positivity) hδ]
      nlinarith
    have hsqrt_le : (‖fhat (zind A) r‖ / (δ * (p : ℝ))) ^ ((1 : ℝ) / 2) ≤ 1 / δ ^ ((1 : ℝ) / 2) := by
      calc (‖fhat (zind A) r‖ / (δ * (p : ℝ))) ^ ((1 : ℝ) / 2)
          ≤ (1 / δ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hrat_le (by norm_num)
        _ = 1 / δ ^ ((1 : ℝ) / 2) := by
            rw [one_div, Real.inv_rpow hδ.le, ← one_div]
    have hceil := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * (L : ℝ) *
        (‖fhat (zind A) r‖ / (δ * (p : ℝ))) ^ ((1 : ℝ) / 2) by positivity)
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    have h4 : 4 * (L : ℝ) * (‖fhat (zind A) r‖ / (δ * (p : ℝ))) ^ ((1 : ℝ) / 2) ≤
        4 * (L : ℝ) / δ ^ ((1 : ℝ) / 2) := by
      calc 4 * (L : ℝ) * (‖fhat (zind A) r‖ / (δ * (p : ℝ))) ^ ((1 : ℝ) / 2)
          ≤ 4 * (L : ℝ) * (1 / δ ^ ((1 : ℝ) / 2)) := by gcongr
        _ = 4 * (L : ℝ) / δ ^ ((1 : ℝ) / 2) := by ring
    have h48 : 4 * (L : ℝ) / δ ^ ((1 : ℝ) / 2) ≤ 8 * (L : ℝ) / δ ^ ((1 : ℝ) / 2) := by
      rw [div_le_div_iff_of_pos_right (by positivity)]; linarith
    dsimp only [q]
    linarith
  -- Pigeonhole map `Φ : ZMod p → (r : R) → Fin (q r.val)`
  let Φ : ZMod p → ((r : R) → Fin (q r.val)) := fun x r ↦
    ⟨((r.val * x).val * q r.val) / p,
      (Nat.div_lt_iff_lt_mul (Nat.Prime.pos Fact.out)).mpr
        (by rw [mul_comm (q r.val) p]; exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt _) (hq_pos r.val r.property))⟩
  have hcard_lt : Fintype.card ((r : R) → Fin (q r.val)) < Fintype.card (ZMod p) := by
    rw [Fintype.card_pi, ZMod.card]
    simp only [Fintype.card_fin]
    have hprod_eq : ((∏ r : R, q r.val : ℕ) : ℝ) = ∏ r ∈ R, (q r : ℝ) := by
      rw [Nat.cast_prod]
      exact Finset.prod_coe_sort R (fun r ↦ (q r : ℝ))
    have hbase_ge1 : (1 : ℝ) ≤ 8 * (L : ℝ) / δ ^ ((1 : ℝ) / 2) + 2 := by
      have : (0 : ℝ) ≤ 8 * (L : ℝ) / δ ^ ((1 : ℝ) / 2) := by positivity
      linarith
    have hprod_lt : ((∏ r : R, q r.val : ℕ) : ℝ) < (p : ℝ) := by
      rw [hprod_eq]
      calc ∏ r ∈ R, (q r : ℝ)
          ≤ ∏ _r ∈ R, (8 * (L : ℝ) / δ ^ ((1 : ℝ) / 2) + 2) := by
            gcongr with r hr
            exact hq_le r hr
        _ = (8 * (L : ℝ) / δ ^ ((1 : ℝ) / 2) + 2) ^ R.card := by rw [Finset.prod_const]
        _ ≤ (8 * (L : ℝ) / δ ^ ((1 : ℝ) / 2) + 2) ^ (Nat.floor (1 / δ ^ 2)) :=
            pow_le_pow_right₀ hbase_ge1 hR_card
        _ < (p : ℝ) := hp_large
    exact_mod_cast hprod_lt
  obtain ⟨x₁, x₂, hne, hΦeq⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ hcard_lt
  refine ⟨x₁ - x₂, sub_ne_zero.mpr hne, fun r hr0 hbig ↦ ?_⟩
  have hrR : r ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr0, hbig⟩
  have hbox : ((r * x₁).val * q r) / p = ((r * x₂).val * q r) / p := by
    have := congrFun hΦeq ⟨r, hrR⟩
    exact congrArg Fin.val this
  set u₁ := (r * x₁).val
  set u₂ := (r * x₂).val
  have hdiff_lt : |((u₁ : ℝ) * (q r : ℝ)) - ((u₂ : ℝ) * (q r : ℝ))| < (p : ℝ) := by
    have h1 := Nat.div_add_mod (u₁ * q r) p
    have h2 := Nat.div_add_mod (u₂ * q r) p
    rw [hbox] at h1
    have hm1 := Nat.mod_lt (u₁ * q r) (Nat.Prime.pos (Fact.out : p.Prime))
    have hm2 := Nat.mod_lt (u₂ * q r) (Nat.Prime.pos (Fact.out : p.Prime))
    have hI : |((u₁ * q r : ℕ) : ℤ) - ((u₂ * q r : ℕ) : ℤ)| < (p : ℤ) := by
      rw [abs_lt]; constructor <;> omega
    have hR : |(((u₁ * q r : ℕ) : ℤ) : ℝ) - (((u₂ * q r : ℕ) : ℤ) : ℝ)| < (p : ℝ) := by
      exact_mod_cast hI
    push_cast at hR
    exact hR
  have hqr_pos : (0 : ℝ) < (q r : ℝ) := Nat.cast_pos.mpr (hq_pos r hrR)
  have hu_diff : |(u₁ : ℝ) / (p : ℝ) - (u₂ : ℝ) / (p : ℝ)| < 1 / (q r : ℝ) := by
    rw [lt_div_iff₀ hqr_pos]
    have hEq : |(u₁ : ℝ) / (p : ℝ) - (u₂ : ℝ) / (p : ℝ)| * (q r : ℝ) =
        |((u₁ : ℝ) * (q r : ℝ)) - ((u₂ : ℝ) * (q r : ℝ))| / (p : ℝ) := by
      conv_lhs => rw [← abs_of_pos hqr_pos, ← abs_mul]
      conv_rhs => rw [← abs_of_pos hp_pos, ← abs_div]
      congr 1; field_simp [hp_pos.ne']
    rw [hEq, div_lt_one hp_pos]
    exact hdiff_lt
  -- `(r * (x₁ - x₂)).val ≡ u₁ - u₂ (mod p)`
  have hcong : ∃ k : ℤ, (((r * (x₁ - x₂)).val : ℤ)) = (u₁ : ℤ) - (u₂ : ℤ) + k * (p : ℤ) := by
    have hcast : (((r * (x₁ - x₂)).val : ℤ) : ZMod p) = ((((u₁ : ℤ) - (u₂ : ℤ)) : ℤ) : ZMod p) := by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_sub]
    have hdvd : (p : ℤ) ∣ (((r * (x₁ - x₂)).val : ℤ)) - ((u₁ : ℤ) - (u₂ : ℤ)) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp hcast.symm
    rcases hdvd with ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  rcases hcong with ⟨k, hk⟩
  have hdist_le : distToInt (((r * (x₁ - x₂)).val : ℝ) / (p : ℝ)) ≤ 1 / (q r : ℝ) := by
    have hkR : ((r * (x₁ - x₂)).val : ℝ) / (p : ℝ) - (k : ℝ) = (u₁ : ℝ) / (p : ℝ) - (u₂ : ℝ) / (p : ℝ) := by
      have hk' : ((r * (x₁ - x₂)).val : ℝ) = (u₁ : ℝ) - (u₂ : ℝ) + (k : ℝ) * (p : ℝ) := by exact_mod_cast hk
      rw [hk']; field_simp [hp_pos.ne']; ring
    calc distToInt (((r * (x₁ - x₂)).val : ℝ) / (p : ℝ))
        ≤ |((r * (x₁ - x₂)).val : ℝ) / (p : ℝ) - (k : ℝ)| := distToInt_le_abs_sub_int _ k
      _ = |(u₁ : ℝ) / (p : ℝ) - (u₂ : ℝ) / (p : ℝ)| := by rw [hkR]
      _ ≤ 1 / (q r : ℝ) := hu_diff.le
  -- Finally `1 / q r ≤ (1 / (4 * L)) * (δ * p / ‖fhat A r‖)^(1/2)`
  have hqr_ge : 4 * (L : ℝ) * (‖fhat (zind A) r‖ / (δ * (p : ℝ))) ^ ((1 : ℝ) / 2) ≤ (q r : ℝ) :=
    Nat.le_ceil _
  have hfpos : 0 < ‖fhat (zind A) r‖ := lt_of_lt_of_le (by positivity) hbig
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hinv : 1 / (q r : ℝ) ≤ (1 / (4 * (L : ℝ))) * (δ * (p : ℝ) / ‖fhat (zind A) r‖) ^ ((1 : ℝ) / 2) := by
    have hprod1 : (‖fhat (zind A) r‖ / (δ * (p : ℝ))) ^ ((1 : ℝ) / 2) *
        (δ * (p : ℝ) / ‖fhat (zind A) r‖) ^ ((1 : ℝ) / 2) = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      have : (‖fhat (zind A) r‖ / (δ * (p : ℝ))) * (δ * (p : ℝ) / ‖fhat (zind A) r‖) = 1 := by
        field_simp [hfpos.ne', hδ.ne', hp_pos.ne']
      rw [this, Real.one_rpow]
    rw [div_le_iff₀ hqr_pos]
    calc (1 : ℝ)
        = (1 / (4 * (L : ℝ))) * (δ * (p : ℝ) / ‖fhat (zind A) r‖) ^ ((1 : ℝ) / 2) *
            (4 * (L : ℝ) * (‖fhat (zind A) r‖ / (δ * (p : ℝ))) ^ ((1 : ℝ) / 2)) := by
          have h4L : 4 * (L : ℝ) ≠ 0 := by positivity
          calc (1 : ℝ)
              = (‖fhat (zind A) r‖ / (δ * (p : ℝ))) ^ ((1 : ℝ) / 2) *
                  (δ * (p : ℝ) / ‖fhat (zind A) r‖) ^ ((1 : ℝ) / 2) := hprod1.symm
            _ = _ := by field_simp [h4L]
      _ ≤ (1 / (4 * (L : ℝ))) * (δ * (p : ℝ) / ‖fhat (zind A) r‖) ^ ((1 : ℝ) / 2) * (q r : ℝ) := by
          gcongr
  exact hdist_le.trans hinv

/-- Elementary Chernoff binomial-tail bound: for every `γ > 0`, there exists `c > 0` such that
for ALL `N : ℕ`, the number of subsets of `{1, ..., N}` of size at most `c * N` is at most `2 ^ (γ * N)`. -/
lemma card_subsets_le_card_bound {γ : ℝ} (hγ : 0 < γ) :
    ∃ c : ℝ, 0 < c ∧ c < 1 / 2 ∧
      ∀ N : ℕ, ((((Finset.Icc 1 N).powerset.filter (fun E ↦ (E.card : ℝ) ≤ c * (N : ℝ))).card) : ℝ) ≤
        (2 : ℝ) ^ (γ * (N : ℝ)) := by
  -- Pick `k : ℕ` with `1 ≤ k` and `(1/2)^k ≤ γ * log 2 / 4`
  have htend : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / 2) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hev := (tendsto_order.mp htend).2 (γ * Real.log 2 / 4) (by positivity)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨k0, hk0⟩
  let k : ℕ := max k0 (max 1 (Nat.ceil γ + 1))
  have hk_ge1 : 1 ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk_gt_γ : γ < (k : ℝ) := by
    have h1 : (Nat.ceil γ + 1 : ℕ) ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : γ ≤ (Nat.ceil γ : ℝ) := Nat.le_ceil γ
    have h3 : (Nat.ceil γ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h1
    linarith
  have htk_le : ((1 : ℝ) / 2) ^ k < γ * Real.log 2 / 4 := hk0 k (le_max_left _ _)
  let t : ℝ := ((1 : ℝ) / 2) ^ k
  have ht_pos : 0 < t := by positivity
  have ht_lt1 : t < 1 := by
    dsimp only [t]; exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  let c : ℝ := γ / (2 * (k : ℝ))
  have hc_pos : 0 < c := by positivity
  have hc_lt : c < 1 / 2 := by
    dsimp only [c]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨c, hc_pos, hc_lt, fun N ↦ ?_⟩
  let S := (Finset.Icc 1 N).powerset.filter (fun E ↦ (E.card : ℝ) ≤ c * (N : ℝ))
  -- Chernoff tilt: for each `E ∈ S`, `t ^ (c * N) ≤ t ^ E.card`
  have htilt : (S.card : ℝ) * t ^ (c * (N : ℝ)) ≤ (1 + t) ^ N := by
    calc (S.card : ℝ) * t ^ (c * (N : ℝ))
        = ∑ _E ∈ S, t ^ (c * (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ E ∈ S, t ^ E.card := by
          refine Finset.sum_le_sum fun E hE ↦ ?_
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht_lt1.le (Finset.mem_filter.mp hE).2
      _ ≤ ∑ E ∈ (Finset.Icc 1 N).powerset, t ^ E.card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)
      _ = (1 + t) ^ (Finset.Icc 1 N).card := by
          rw [Finset.sum_powerset_apply_card (f := fun j ↦ t ^ j), add_comm 1 t, add_pow]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [mul_comm]
      _ = (1 + t) ^ N := by rw [Nat.card_Icc, show N + 1 - 1 = N by omega]
  -- Evaluate `t ^ (-c) = 2 ^ (γ / 2)` and `1 + t ≤ 2 ^ (γ / 4)`
  have ht_pow : t ^ (c * (N : ℝ)) = (2 : ℝ) ^ (-(γ / 2) * (N : ℝ)) := by
    have ht2 : t = (2 : ℝ) ^ (-(k : ℝ)) := by
      dsimp only [t]
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    rw [ht2, ← Real.rpow_mul (by norm_num)]
    congr 1
    dsimp only [c]
    have hk0' : (k : ℝ) ≠ 0 := by positivity
    field_simp [hk0']
  have h1t : 1 + t ≤ (2 : ℝ) ^ (γ / 4) := by
    have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have h2 : Real.exp t ≤ Real.exp (γ * Real.log 2 / 4) := Real.exp_le_exp.mpr htk_le.le
    have h3 : Real.exp (γ * Real.log 2 / 4) = (2 : ℝ) ^ (γ / 4) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    linarith
  have h1tN : (1 + t) ^ N ≤ (2 : ℝ) ^ ((γ / 4) * (N : ℝ)) := by
    calc (1 + t) ^ N ≤ ((2 : ℝ) ^ (γ / 4)) ^ N := pow_le_pow_left₀ (by positivity) h1t N
      _ = (2 : ℝ) ^ ((γ / 4) * (N : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [ht_pow] at htilt
  have hpos_rpow : (0 : ℝ) < (2 : ℝ) ^ (-(γ / 2) * (N : ℝ)) := by positivity
  calc (S.card : ℝ)
      = ((S.card : ℝ) * (2 : ℝ) ^ (-(γ / 2) * (N : ℝ))) * (2 : ℝ) ^ ((γ / 2) * (N : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add (by norm_num), show -(γ / 2) * (N : ℝ) + (γ / 2) * (N : ℝ) = 0 by ring,
          Real.rpow_zero, mul_one]
    _ ≤ (2 : ℝ) ^ ((γ / 4) * (N : ℝ)) * (2 : ℝ) ^ ((γ / 2) * (N : ℝ)) := by
        gcongr; exact htilt.trans h1tN
    _ = (2 : ℝ) ^ ((3 * γ / 4) * (N : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    _ ≤ (2 : ℝ) ^ (γ * (N : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)

set_option maxHeartbeats 800000 in
/-- Proposition 6 of Green (2004) (Container Family Theorem):
for every `ε > 0` and `γ > 0`, for all sufficiently large `N`, there is a family `ℱ` of at most
`2^(γ N)` subsets of `{1, ..., N}` such that every `F ∈ ℱ` has at most `ε * N^2` additive triples,
and every sum-free set `A ⊆ {1, ..., N}` is contained in some `F ∈ ℱ`. -/
theorem exists_container_family {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) :
    ∀ᶠ N : ℕ in atTop, ∃ ℱ : Finset (Finset ℕ),
      (ℱ.card : ℝ) ≤ (2 : ℝ) ^ (γ * (N : ℝ)) ∧
      (∀ F ∈ ℱ, F ⊆ Finset.Icc 1 N ∧ ((additiveTriples F).card : ℝ) ≤ ε * (N : ℝ) ^ 2) ∧
      (∀ A ∈ sumFreeSets N, ∃ F ∈ ℱ, A ⊆ F) := by
  classical
  -- Choose `c > 0` from `card_subsets_le_card_bound` for `γ / 3`
  obtain ⟨c, hc0, _, htail⟩ := card_subsets_le_card_bound (show 0 < γ / 3 by positivity)
  -- Choose `ε₀ > 0` so that:
  -- (a) `ε₀ ≤ min 1 (min (ε / 32) (c / 4))`
  -- Then in `ZMod p` with `2 * N < p ≤ 4 * N`:
  -- `ε₀ * p ≤ (c / 4) * (4 * N) = c * N` (so `|A \ A'| ≤ c * N`),
  -- `ε₀ * p^2 ≤ (ε / 32) * (16 * N^2) = (ε / 2) * N^2`,
  -- AND adding `|E| ≤ c * N` elements... wait: we ALSO need `3 * (ε₀ * p) * N ≤ (ε / 2) * N^2`,
  -- i.e. `12 * ε₀ ≤ ε / 2`, which ALREADY holds since `ε₀ ≤ ε / 32`!
  set ε₀ : ℝ := min 1 (min (ε / 32) (c / 4))
  have hε₀_pos : 0 < ε₀ := by positivity
  have hε₀_le1 : ε₀ ≤ 1 := min_le_left _ _
  have hε₀_le_eps : ε₀ ≤ ε / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀_le_c : ε₀ ≤ c / 4 := (min_le_right _ _).trans (min_le_right _ _)
  -- Choose constant stride `K : ℕ` so that `M = p / K` satisfies:
  -- `M ≤ (γ / 3) * N` (since `p ≤ 4 * N`, need `K ≥ 12 / γ`),
  -- `100 * M ≤ ε₀ * p` (need `K ≥ 100 / ε₀`), and `K ≥ 100`.
  set K : ℕ := max 100 (max (Nat.ceil (12 / γ) + 1) (Nat.ceil (100 / ε₀) + 1))
  have hK100 : 100 ≤ K := le_max_left _ _
  have hK_γ : 12 / γ < (K : ℝ) := by
    have h1 : Nat.ceil (12 / γ) + 1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    have h2 : 12 / γ ≤ (Nat.ceil (12 / γ) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (12 / γ) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast h1
    linarith
  have hK_ε : 100 / ε₀ < (K : ℝ) := by
    have h1 : Nat.ceil (100 / ε₀) + 1 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    have h2 : 100 / ε₀ ≤ (Nat.ceil (100 / ε₀) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (100 / ε₀) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast h1
    linarith
  -- Compute constant `δ` for Proposition 3 & Proposition 5!
  set ε₂ : ℝ := ε₀ ^ 2 / 192
  set ε₃ : ℝ := ε₀ ^ 2 / 12
  set δ : ℝ := (1 / 16 : ℝ) * ε₀ ^ 2 * ε₂ * ε₃ ^ ((1 : ℝ) / 2)
  have hδ_pos : 0 < δ := by positivity
  -- Threshold `P0` so that `(8 * (K + 2) / δ^(1/2) + 2) ^ ⌊1 / δ^2⌋ < 2 * N` and `4 * N ≤ 2 ^ ((γ / 3) * N)`
  set B_dir : ℝ := (8 * ((K + 2 : ℕ) : ℝ) / δ ^ ((1 : ℝ) / 2) + 2) ^ (Nat.floor (1 / δ ^ 2))
  -- Also need `4 * N ≤ 2 ^ ((γ / 3) * N)` eventually!
  have hev_exp : ∀ᶠ N : ℕ in atTop, 4 * (N : ℝ) ≤ (2 : ℝ) ^ ((γ / 3) * (N : ℝ)) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hrate : 0 < (γ / 3) * Real.log 2 := by positivity
    -- `(γ/3 * log 2)^2 * N^2 / 2 ≤ exp((γ/3 * log 2) * N) = 2 ^ ((γ/3) * N)`
    refine Filter.eventually_atTop.mpr ⟨Nat.ceil (8 / ((γ / 3) * Real.log 2) ^ 2) + 1, fun N hN ↦ ?_⟩
    have hNge : 8 / ((γ / 3) * Real.log 2) ^ 2 < (N : ℝ) := by
      have h1 : (Nat.ceil (8 / ((γ / 3) * Real.log 2) ^ 2) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN
      linarith [Nat.le_ceil (8 / ((γ / 3) * Real.log 2) ^ 2)]
    set x : ℝ := (γ / 3) * Real.log 2 * (N : ℝ)
    have hx_nonneg : 0 ≤ x := by positivity
    have hexp_ge : x ^ 2 / 2 ≤ Real.exp x := by
      have h := Real.sum_le_exp_of_nonneg hx_nonneg 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have h2eq : (2 : ℝ) ^ ((γ / 3) * (N : ℝ)) = Real.exp x := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; dsimp only [x]; ring
    rw [h2eq]
    have h4N : 4 * (N : ℝ) ≤ x ^ 2 / 2 := by
      have hsq : 8 * (N : ℝ) ≤ ((γ / 3) * Real.log 2) ^ 2 * (N : ℝ) ^ 2 := by
        have h1 : 8 ≤ ((γ / 3) * Real.log 2) ^ 2 * (N : ℝ) := by
          rw [div_lt_iff₀ (by positivity)] at hNge; linarith
        nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
      dsimp only [x]; linarith
    exact h4N.trans hexp_ge
  filter_upwards [hev_exp, Filter.eventually_ge_atTop (max (100 * K ^ 2) (Nat.ceil B_dir + 1))] with N h4N_exp hN_big
  have hN_ge_K : 100 * K ^ 2 ≤ N := le_trans (le_max_left _ _) hN_big
  have hN_gt_B : B_dir < (N : ℝ) := by
    have h1 : (Nat.ceil B_dir : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hN_big
    linarith [Nat.le_ceil B_dir]
  -- Pick a Bertrand prime `p` with `2 * N < p ≤ 4 * N`!
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have : Fact p.Prime := ⟨hp_prime⟩
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have hp_le_4N : p ≤ 4 * N := by omega
  set M : ℕ := p / K
  have hM10 : 10 ≤ M := by
    have : 10 * K ≤ p := by nlinarith
    exact (Nat.le_div_iff_mul_le (by omega)).mpr this
  have h4M_le_p : 4 * M ≤ p := by
    have : M * K ≤ p := Nat.div_mul_le_self p K
    nlinarith
  have hL_le_K2 : p / M + 1 ≤ K + 2 := by
    have hK_le_M : K ≤ M := by
      have : K * K ≤ p := by nlinarith
      exact (Nat.le_div_iff_mul_le (by omega)).mpr this
    have hp_lt : p < M * (K + 1) := by
      have h1 := Nat.div_add_mod p K
      have h2 := Nat.mod_lt p (by omega : 0 < K)
      dsimp only [M] at hK_le_M ⊢
      nlinarith
    have hdiv_lt : p / M < K + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [mul_comm] using hp_lt)
    omega
  have h100M : 100 * (M : ℝ) ≤ ε₀ * (p : ℝ) := by
    have hMK : (M : ℝ) * (K : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.div_mul_le_self p K
    have h100 : (100 : ℝ) < ε₀ * (K : ℝ) := by linarith [(div_lt_iff₀ hε₀_pos).mp hK_ε]
    nlinarith
  -- Define the base family of granular sets pulled back to `Icc 1 N`:
  let pull : Finset (ZMod p) → Finset ℕ := fun S ↦ (Finset.Icc 1 N).filter (fun n ↦ (n : ZMod p) ∈ S)
  let baseFam : Finset (Finset ℕ) :=
    ((Finset.univ.filter (fun d : ZMod p ↦ d ≠ 0)) ×ˢ (Finset.univ : Finset (Fin M)).powerset).image
      (fun p_dT ↦ pull (p_dT.2.biUnion (progPart p M p_dT.1)))
  let smallErr : Finset (Finset ℕ) :=
    (Finset.Icc 1 N).powerset.filter (fun E ↦ (E.card : ℝ) ≤ c * (N : ℝ))
  let ℱ_raw : Finset (Finset ℕ) :=
    (baseFam ×ˢ smallErr).image (fun p_FE ↦ p_FE.1 ∪ p_FE.2)
  let ℱ : Finset (Finset ℕ) :=
    ℱ_raw.filter (fun F ↦ ((additiveTriples F).card : ℝ) ≤ ε * (N : ℝ) ^ 2)
  refine ⟨ℱ, ?_, ?_, ?_⟩
  · -- Cardinality bound `|ℱ| ≤ 2^(γ N)`
    have hcard_ℱ : (ℱ.card : ℝ) ≤ (p : ℝ) * (2 : ℝ) ^ M * (smallErr.card : ℝ) := by
      have h1 : ℱ.card ≤ ℱ_raw.card := Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : ℱ_raw.card ≤ baseFam.card * smallErr.card := by
        exact Finset.card_image_le.trans (by rw [Finset.card_product])
      have h3 : baseFam.card ≤ p * 2 ^ M := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_right _
          ((Finset.card_le_univ (Finset.univ.filter (fun d : ZMod p ↦ d ≠ 0))).trans_eq (ZMod.card p))
      have h4 : ℱ.card ≤ p * 2 ^ M * smallErr.card := h1.trans (h2.trans (Nat.mul_le_mul_right _ h3))
      exact_mod_cast h4
    have hp_le_exp : (p : ℝ) ≤ (2 : ℝ) ^ ((γ / 3) * (N : ℝ)) := by
      have hp4 : (p : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hp_le_4N
      exact hp4.trans h4N_exp
    have h2M_le : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ ((γ / 3) * (N : ℝ)) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hMK : (M : ℝ) * (K : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.div_mul_le_self p K
      have hp4 : (p : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hp_le_4N
      have h12 : (12 : ℝ) < γ * (K : ℝ) := by linarith [(div_lt_iff₀ hγ).mp hK_γ]
      nlinarith
    have herr_le : (smallErr.card : ℝ) ≤ (2 : ℝ) ^ ((γ / 3) * (N : ℝ)) := htail N
    calc (ℱ.card : ℝ)
        ≤ (p : ℝ) * (2 : ℝ) ^ M * (smallErr.card : ℝ) := hcard_ℱ
      _ ≤ (2 : ℝ) ^ ((γ / 3) * (N : ℝ)) * (2 : ℝ) ^ ((γ / 3) * (N : ℝ)) *
          (2 : ℝ) ^ ((γ / 3) * (N : ℝ)) := by gcongr
      _ = (2 : ℝ) ^ (γ * (N : ℝ)) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1; ring
  · -- Every `F ∈ ℱ` is a subset of `Icc 1 N` with `≤ ε * N^2` additive triples
    intro F hF
    rcases Finset.mem_filter.mp hF with ⟨hFraw, hFtrip⟩
    refine ⟨?_, hFtrip⟩
    rcases Finset.mem_image.mp hFraw with ⟨⟨F0, E⟩, hFE, rfl⟩
    rcases Finset.mem_product.mp hFE with ⟨hF0, hE⟩
    rcases Finset.mem_image.mp hF0 with ⟨_, _, rfl⟩
    exact Finset.union_subset (Finset.filter_subset _ _) (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1)
  · -- Every sum-free `A ∈ sumFreeSets N` is contained in some `F ∈ ℱ`
    intro A hA
    have hA_sub : A ⊆ Finset.Icc 1 N := (Finset.mem_filter.mp hA).1 |> Finset.mem_powerset.mp
    have hA_sf : IsSumFreeFinset A := (Finset.mem_filter.mp hA).2
    let AZ : Finset (ZMod p) := A.image (Nat.cast : ℕ → ZMod p)
    -- `AZ` is sum-free in `ZMod p` because `2 * N < p`!
    have hAZ_sf : ∀ x ∈ AZ, ∀ y ∈ AZ, x + y ∉ AZ := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
      rcases Finset.mem_image.mp hxy with ⟨c, hc, hEq⟩
      have ha_le := (Finset.mem_Icc.mp (hA_sub ha)).2
      have hb_le := (Finset.mem_Icc.mp (hA_sub hb)).2
      have hc_le := (Finset.mem_Icc.mp (hA_sub hc)).2
      have hv := congrArg ZMod.val hEq
      rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      exact hA_sf a ha b hb (hv ▸ hc)
    -- Apply Proposition 5 to get a good length `d : ZMod p` for `AZ`!
    have hp_dir : (8 * ((p / M + 1 : ℕ) : ℝ) / δ ^ ((1 : ℝ) / 2) + 2) ^ (Nat.floor (1 / δ ^ 2)) < (p : ℝ) := by
      have hbase : 8 * ((p / M + 1 : ℕ) : ℝ) / δ ^ ((1 : ℝ) / 2) + 2 ≤
          8 * ((K + 2 : ℕ) : ℝ) / δ ^ ((1 : ℝ) / 2) + 2 := by
        have : ((p / M + 1 : ℕ) : ℝ) ≤ ((K + 2 : ℕ) : ℝ) := by exact_mod_cast hL_le_K2
        gcongr
      have hpow : (8 * ((p / M + 1 : ℕ) : ℝ) / δ ^ ((1 : ℝ) / 2) + 2) ^ (Nat.floor (1 / δ ^ 2)) ≤ B_dir :=
        pow_le_pow_left₀ (by positivity) hbase _
      have hNp : (N : ℝ) < (p : ℝ) := by exact_mod_cast (show N < p by omega)
      linarith
    obtain ⟨d, hgood⟩ := prop5_exists_good_length (Nat.succ_pos _) hδ_pos hp_dir AZ
    -- Apply Proposition 3 and Proposition 4!
    have hprop3 := prop3_good_length (by omega : 3 ≤ M) h4M_le_p AZ hε₀_pos (by positivity) (by positivity) hgood
    have hprop4 := prop4_granular_almost_sumfree hM10 hε₀_pos hε₀_le1 h100M hAZ_sf hgood.1 hprop3
    let A' := granularSet AZ M d ε₀
    let F0 := pull A'
    let E := A \ F0
    -- Show `|E| ≤ ε₀ * p ≤ c * N`
    have hE_card : (E.card : ℝ) ≤ ε₀ * (p : ℝ) := by
      have himg : E.image (Nat.cast : ℕ → ZMod p) ⊆ AZ \ A' := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
        rcases Finset.mem_sdiff.mp ha with ⟨haA, hanotF0⟩
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ haA, fun hmem ↦ hanotF0 ?_⟩
        exact Finset.mem_filter.mpr ⟨hA_sub haA, hmem⟩
      have hinj : Set.InjOn (Nat.cast : ℕ → ZMod p) (E : Set ℕ) := by
        intro a ha b hb hEq
        have ha_le := (Finset.mem_Icc.mp (hA_sub (Finset.mem_sdiff.mp ha).1)).2
        have hb_le := (Finset.mem_Icc.mp (hA_sub (Finset.mem_sdiff.mp hb).1)).2
        have hv := congrArg ZMod.val hEq
        rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      have hle : E.card ≤ (AZ \ A').card := by
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card himg
      exact (Nat.cast_le.mpr hle).trans (card_sdiff_granularSet_le (by omega : 1 ≤ M) AZ hgood.1 hε₀_pos)
    have hE_le_cN : (E.card : ℝ) ≤ c * (N : ℝ) := by
      have hp4 : (p : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hp_le_4N
      nlinarith
    -- Show `additiveTriples (F0 ∪ E)` has size `≤ ε * N^2`!
    have hF0_trip : ((additiveTriples F0).card : ℝ) ≤ ε₀ * (p : ℝ) ^ 2 := by
      have himg : (additiveTriples F0).image (fun t ↦ ((t.1 : ZMod p), (t.2.1 : ZMod p), (t.2.2 : ZMod p))) ⊆
          zmodTriples A' := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨⟨a, b, c⟩, ht, rfl⟩
        rcases Finset.mem_filter.mp ht with ⟨hprod, hsum⟩
        rcases Finset.mem_product.mp hprod with ⟨ha, hbc⟩
        rcases Finset.mem_product.mp hbc with ⟨hb, hc⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨(Finset.mem_filter.mp ha).2, Finset.mem_product.mpr
            ⟨(Finset.mem_filter.mp hb).2, (Finset.mem_filter.mp hc).2⟩⟩, ?_⟩
        dsimp; rw [← Nat.cast_add, hsum]
      have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ ↦ ((t.1 : ZMod p), (t.2.1 : ZMod p), (t.2.2 : ZMod p)))
          (additiveTriples F0 : Set (ℕ × ℕ × ℕ)) := by
        intro t₁ ht₁ t₂ ht₂ hEq
        simp only [Prod.mk.injEq] at hEq
        have hlt : ∀ t ∈ additiveTriples F0, t.1 < p ∧ t.2.1 < p ∧ t.2.2 < p := fun t ht ↦ by
          rcases Finset.mem_product.mp (Finset.mem_filter.mp ht).1 with ⟨h1, h23⟩
          rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
          have b1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
          have b2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).2
          have b3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h3).1).2
          exact ⟨by omega, by omega, by omega⟩
        have l1 := hlt t₁ ht₁
        have l2 := hlt t₂ ht₂
        have c1 : t₁.1 = t₂.1 := by
          have := congrArg ZMod.val hEq.1
          rwa [ZMod.val_natCast_of_lt l1.1, ZMod.val_natCast_of_lt l2.1] at this
        have c2 : t₁.2.1 = t₂.2.1 := by
          have := congrArg ZMod.val hEq.2.1
          rwa [ZMod.val_natCast_of_lt l1.2.1, ZMod.val_natCast_of_lt l2.2.1] at this
        have c3 : t₁.2.2 = t₂.2.2 := by
          have := congrArg ZMod.val hEq.2.2
          rwa [ZMod.val_natCast_of_lt l1.2.2, ZMod.val_natCast_of_lt l2.2.2] at this
        exact Prod.ext c1 (Prod.ext c2 c3)
      have hle : (additiveTriples F0).card ≤ (zmodTriples A').card := by
        rw [← Finset.card_image_of_injOn hinj]
        exact Finset.card_le_card himg
      exact (Nat.cast_le.mpr hle).trans hprop4
    have hFE_trip : ((additiveTriples (F0 ∪ E)).card : ℝ) ≤ ε * (N : ℝ) ^ 2 := by
      let extra1 := (E ×ˢ Finset.Icc 1 N).image (fun q : ℕ × ℕ ↦ (q.1, q.2, q.1 + q.2))
      let extra2 := (Finset.Icc 1 N ×ˢ E).image (fun q : ℕ × ℕ ↦ (q.1, q.2, q.1 + q.2))
      let extra3 := (Finset.Icc 1 N ×ˢ E).image (fun q : ℕ × ℕ ↦ (q.1, q.2 - q.1, q.2))
      have hsub_tr : additiveTriples (F0 ∪ E) ⊆ additiveTriples F0 ∪ extra1 ∪ extra2 ∪ extra3 := by
        intro t ht
        rcases Finset.mem_filter.mp ht with ⟨hprod, hsum⟩
        rcases Finset.mem_product.mp hprod with ⟨h1, h23⟩
        rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
        have h1I : t.1 ∈ Finset.Icc 1 N := by
          rcases Finset.mem_union.mp h1 with h | h
          · exact (Finset.mem_filter.mp h).1
          · exact hA_sub (Finset.mem_sdiff.mp h).1
        have h2I : t.2.1 ∈ Finset.Icc 1 N := by
          rcases Finset.mem_union.mp h2 with h | h
          · exact (Finset.mem_filter.mp h).1
          · exact hA_sub (Finset.mem_sdiff.mp h).1
        by_cases h1E : t.1 ∈ E
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨(t.1, t.2.1), Finset.mem_product.mpr ⟨h1E, h2I⟩,
              Prod.ext rfl (Prod.ext rfl hsum)⟩)))
        · by_cases h2E : t.2.1 ∈ E
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨(t.1, t.2.1), Finset.mem_product.mpr ⟨h1I, h2E⟩,
                Prod.ext rfl (Prod.ext rfl hsum)⟩))
          · by_cases h3E : t.2.2 ∈ E
            · exact Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨(t.1, t.2.2), Finset.mem_product.mpr ⟨h1I, h3E⟩,
                  Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)⟩)
            · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨(Finset.mem_union.mp h1).resolve_right h1E,
                 Finset.mem_product.mpr ⟨(Finset.mem_union.mp h2).resolve_right h2E,
                   (Finset.mem_union.mp h3).resolve_right h3E⟩⟩, hsum⟩
      have hcard_ex : (additiveTriples (F0 ∪ E)).card ≤ (additiveTriples F0).card + 3 * (E.card * N) := by
        have hIccN : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
        have he1 : extra1.card ≤ E.card * N :=
          Finset.card_image_le.trans (by rw [Finset.card_product, hIccN])
        have he2 : extra2.card ≤ E.card * N :=
          Finset.card_image_le.trans (by rw [Finset.card_product, hIccN, mul_comm])
        have he3 : extra3.card ≤ E.card * N :=
          Finset.card_image_le.trans (by rw [Finset.card_product, hIccN, mul_comm])
        calc (additiveTriples (F0 ∪ E)).card
            ≤ (additiveTriples F0 ∪ extra1 ∪ extra2 ∪ extra3).card := Finset.card_le_card hsub_tr
          _ ≤ (additiveTriples F0 ∪ extra1 ∪ extra2).card + extra3.card := Finset.card_union_le _ _
          _ ≤ (additiveTriples F0 ∪ extra1).card + extra2.card + extra3.card := by
              gcongr; exact Finset.card_union_le _ _
          _ ≤ (additiveTriples F0).card + extra1.card + extra2.card + extra3.card := by
              gcongr; exact Finset.card_union_le _ _
          _ ≤ (additiveTriples F0).card + 3 * (E.card * N) := by omega
      have hcardR : ((additiveTriples (F0 ∪ E)).card : ℝ) ≤
          ((additiveTriples F0).card : ℝ) + 3 * (E.card : ℝ) * (N : ℝ) := by
        have : ((additiveTriples (F0 ∪ E)).card : ℝ) ≤
            ((additiveTriples F0).card : ℝ) + 3 * ((E.card : ℝ) * (N : ℝ)) := by exact_mod_cast hcard_ex
        linarith
      have hp4 : (p : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hp_le_4N
      have hp_sq : (p : ℝ) ^ 2 ≤ 16 * (N : ℝ) ^ 2 := by nlinarith
      calc ((additiveTriples (F0 ∪ E)).card : ℝ)
          ≤ ((additiveTriples F0).card : ℝ) + 3 * (E.card : ℝ) * (N : ℝ) := hcardR
        _ ≤ ε₀ * (p : ℝ) ^ 2 + 3 * (ε₀ * (p : ℝ)) * (N : ℝ) := by gcongr
        _ ≤ ε₀ * (16 * (N : ℝ) ^ 2) + 3 * (ε₀ * (4 * (N : ℝ))) * (N : ℝ) := by gcongr
        _ = 28 * ε₀ * (N : ℝ) ^ 2 := by ring
        _ ≤ ε * (N : ℝ) ^ 2 := by
            have h28 : 28 * ε₀ ≤ ε := by linarith
            gcongr
    refine ⟨F0 ∪ E, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(F0, E),
      Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨(d, granularIndex AZ M d ε₀),
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ d, hgood.1⟩,
          Finset.mem_powerset.mpr (Finset.subset_univ _)⟩, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hA_sub), hE_le_cN⟩⟩,
      rfl⟩, hFE_trip⟩, ?_⟩
    intro a ha
    by_cases haF0 : a ∈ F0
    · exact Finset.mem_union_left _ haF0
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha, haF0⟩)

end JSP000616
