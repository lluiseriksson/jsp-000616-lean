import JSP000616.Defs

open Filter Real Finset
open scoped Pointwise Topology

namespace JSP000616

/-- Sum-free subsets of `{1, ..., n}` contained in `{x | n + 1 ≤ 3 * x}`, i.e. `[⌈(n+1)/3⌉, n]`. -/
def upperThirdSF (n : ℕ) : Finset (Finset ℕ) :=
  (sumFreeSets n).filter (fun A ↦ ∀ x ∈ A, n + 1 ≤ 3 * x)

/-- Sum-free subsets of `{1, ..., n}` whose minimum element is `m`. -/
def minFiberSF (n m : ℕ) : Finset (Finset ℕ) :=
  (sumFreeSets n).filter (fun A ↦ m ∈ A ∧ ∀ x ∈ A, m ≤ x)

/-- The universal Cameron–Erdős fiber weight `w K`:
`2 ^ (-K/2) * ∑_{S ⊆ [0, K], 0 ∈ S} 2 ^ (-|(S + S) ∩ [0, K]|)`. -/
noncomputable def w (K : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(K : ℝ) / 2) *
    ∑ S ∈ (Finset.Icc 0 K).powerset.filter (fun S ↦ 0 ∈ S),
      (2 : ℝ) ^ (-((((S + S).filter (· ≤ K)).card : ℝ)))

lemma w_nonneg (K : ℕ) : 0 ≤ w K := by
  unfold w
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun S _ ↦ by positivity)

/-- Basic 1D sumset lower bound: for nonempty `S : Finset ℕ`, `2 * S.card - 1 ≤ (S + S).card`. -/
lemma two_mul_card_sub_one_le_card_add_self {S : Finset ℕ} (hS : S.Nonempty) :
    2 * S.card - 1 ≤ (S + S).card := by
  let a := S.min' hS
  let b := S.max' hS
  have ha : a ∈ S := Finset.min'_mem S hS
  have hb : b ∈ S := Finset.max'_mem S hS
  let L := S.image (a + ·)
  let R := (S.erase a).image (· + b)
  have hL_sub : L ⊆ S + S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    exact Finset.add_mem_add ha hy
  have hR_sub : R ⊆ S + S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    exact Finset.add_mem_add (Finset.mem_of_mem_erase hy) hb
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    rcases Finset.mem_image.mp hxL with ⟨y₁, hy₁, rfl⟩
    rcases Finset.mem_image.mp hxR with ⟨y₂, hy₂, hEq⟩
    have h1 : y₁ ≤ b := Finset.le_max' S y₁ hy₁
    have h2 : a < y₂ := lt_of_le_of_ne (Finset.min'_le S y₂ (Finset.mem_of_mem_erase hy₂))
      (Ne.symm (Finset.ne_of_mem_erase hy₂))
    omega
  have hcardL : L.card = S.card :=
    Finset.card_image_of_injective S (fun _ _ h ↦ by omega)
  have hcardR : R.card = S.card - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_erase_of_mem ha]
  have hU : (L ∪ R).card ≤ (S + S).card := Finset.card_le_card (Finset.union_subset hL_sub hR_sub)
  rw [Finset.card_union_of_disjoint hdisj, hcardL, hcardR] at hU
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr hS
  omega

/-- Exact Cameron–Erdős bijection for `minFiberSF n m` when `n + 1 ≤ 3 * m` and `2 * m ≤ n`. -/
lemma minFiberSF_card_div_eq_w {n m : ℕ} (hm1 : n + 1 ≤ 3 * m) (hm2 : 2 * m ≤ n) :
    ((minFiberSF n m).card : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 2) = w (n - 2 * m) := by
  set K := n - 2 * m
  have hn : n = 2 * m + K := by omega
  have hmK : K + 1 ≤ m := by omega
  let W := Finset.Icc m (m + K)
  let M := Finset.Icc (m + K + 1) (2 * m - 1)
  let Z := Finset.Icc (2 * m) n
  let S0 := (Finset.Icc 0 K).powerset.filter (fun S ↦ 0 ∈ S)
  let target : Finset (Σ S : Finset ℕ, Finset ℕ × Finset ℕ) :=
    S0.sigma fun S ↦ M.powerset ×ˢ (Finset.Icc 0 K \ (S + S).filter (· ≤ K)).powerset
  have hcard_bij : (minFiberSF n m).card = target.card := by
    refine Finset.card_bij
      (fun A _ ↦ ⟨(A ∩ W).image (· - m), (A ∩ M, (A ∩ Z).image (· - 2 * m))⟩) ?_ ?_ ?_
    · intro A hA
      simp only [minFiberSF, sumFreeSets, Finset.mem_filter, Finset.mem_powerset] at hA
      rcases hA with ⟨⟨hA_sub, hA_sf⟩, hmA, hmin⟩
      simp only [target, Finset.mem_sigma, S0, Finset.mem_filter, Finset.mem_powerset,
        Finset.mem_product]
      refine ⟨⟨?_, ?_⟩, Finset.inter_subset_right, ?_⟩
      · intro u hu
        rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
        have hxW := (Finset.mem_inter.mp hx).2
        simp only [W, Finset.mem_Icc] at hxW ⊢
        omega
      · refine Finset.mem_image.mpr ⟨m, Finset.mem_inter.mpr ⟨hmA, ?_⟩, by omega⟩
        simp only [W, Finset.mem_Icc]; omega
      · intro v hv
        rcases Finset.mem_image.mp hv with ⟨z, hz, rfl⟩
        rcases Finset.mem_inter.mp hz with ⟨hzA, hzZ⟩
        simp only [Z, Finset.mem_Icc] at hzZ
        rw [Finset.mem_sdiff]
        refine ⟨by simp only [Finset.mem_Icc]; omega, fun hbad ↦ ?_⟩
        rw [Finset.mem_filter] at hbad
        rcases Finset.mem_add.mp hbad.1 with ⟨u₁, hu₁, u₂, hu₂, hsum⟩
        rcases Finset.mem_image.mp hu₁ with ⟨x₁, hx₁, rfl⟩
        rcases Finset.mem_image.mp hu₂ with ⟨x₂, hx₂, rfl⟩
        rcases Finset.mem_inter.mp hx₁ with ⟨hx₁A, hx₁W⟩
        rcases Finset.mem_inter.mp hx₂ with ⟨hx₂A, hx₂W⟩
        simp only [W, Finset.mem_Icc] at hx₁W hx₂W
        have hEq : x₁ + x₂ = z := by omega
        exact hA_sf x₁ hx₁A x₂ hx₂A (hEq ▸ hzA)
    · intro A₁ hA₁ A₂ hA₂ hEq
      simp only [minFiberSF, sumFreeSets, Finset.mem_filter, Finset.mem_powerset] at hA₁ hA₂
      have h1 : (A₁ ∩ W).image (· - m) = (A₂ ∩ W).image (· - m) := congrArg Sigma.fst hEq
      have h2 : A₁ ∩ M = A₂ ∩ M := by
        have := (Sigma.mk.inj_iff.mp hEq).2
        rw [heq_eq_eq] at this
        exact congrArg Prod.fst this
      have h3 : (A₁ ∩ Z).image (· - 2 * m) = (A₂ ∩ Z).image (· - 2 * m) := by
        have := (Sigma.mk.inj_iff.mp hEq).2
        rw [heq_eq_eq] at this
        exact congrArg Prod.snd this
      have hW_eq : A₁ ∩ W = A₂ ∩ W := by
        ext x
        constructor <;> intro hx
        · have hxW := (Finset.mem_inter.mp hx).2
          simp only [W, Finset.mem_Icc] at hxW
          have : x - m ∈ (A₂ ∩ W).image (· - m) := h1 ▸ Finset.mem_image_of_mem _ hx
          rcases Finset.mem_image.mp this with ⟨y, hy, hyEq⟩
          have hyW := (Finset.mem_inter.mp hy).2
          simp only [W, Finset.mem_Icc] at hyW
          have : y = x := by omega
          exact this ▸ hy
        · have hxW := (Finset.mem_inter.mp hx).2
          simp only [W, Finset.mem_Icc] at hxW
          have : x - m ∈ (A₁ ∩ W).image (· - m) := h1.symm ▸ Finset.mem_image_of_mem _ hx
          rcases Finset.mem_image.mp this with ⟨y, hy, hyEq⟩
          have hyW := (Finset.mem_inter.mp hy).2
          simp only [W, Finset.mem_Icc] at hyW
          have : y = x := by omega
          exact this ▸ hy
      have hZ_eq : A₁ ∩ Z = A₂ ∩ Z := by
        ext x
        constructor <;> intro hx
        · have hxZ := (Finset.mem_inter.mp hx).2
          simp only [Z, Finset.mem_Icc] at hxZ
          have : x - 2 * m ∈ (A₂ ∩ Z).image (· - 2 * m) := h3 ▸ Finset.mem_image_of_mem _ hx
          rcases Finset.mem_image.mp this with ⟨y, hy, hyEq⟩
          have hyZ := (Finset.mem_inter.mp hy).2
          simp only [Z, Finset.mem_Icc] at hyZ
          have : y = x := by omega
          exact this ▸ hy
        · have hxZ := (Finset.mem_inter.mp hx).2
          simp only [Z, Finset.mem_Icc] at hxZ
          have : x - 2 * m ∈ (A₁ ∩ Z).image (· - 2 * m) := h3.symm ▸ Finset.mem_image_of_mem _ hx
          rcases Finset.mem_image.mp this with ⟨y, hy, hyEq⟩
          have hyZ := (Finset.mem_inter.mp hy).2
          simp only [Z, Finset.mem_Icc] at hyZ
          have : y = x := by omega
          exact this ▸ hy
      ext x
      constructor <;> intro hx
      · have hxm : m ≤ x := hA₁.2.2 x hx
        have hxn : x ≤ n := (Finset.mem_Icc.mp (hA₁.1.1 hx)).2
        by_cases h1x : x ≤ m + K
        · have : x ∈ A₁ ∩ W := Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr ⟨hxm, h1x⟩⟩
          exact (Finset.mem_inter.mp (hW_eq ▸ this)).1
        · by_cases h2x : x < 2 * m
          · have : x ∈ A₁ ∩ M := Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
            exact (Finset.mem_inter.mp (h2 ▸ this)).1
          · have : x ∈ A₁ ∩ Z := Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr ⟨by omega, hxn⟩⟩
            exact (Finset.mem_inter.mp (hZ_eq ▸ this)).1
      · have hxm : m ≤ x := hA₂.2.2 x hx
        have hxn : x ≤ n := (Finset.mem_Icc.mp (hA₂.1.1 hx)).2
        by_cases h1x : x ≤ m + K
        · have : x ∈ A₂ ∩ W := Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr ⟨hxm, h1x⟩⟩
          exact (Finset.mem_inter.mp (hW_eq.symm ▸ this)).1
        · by_cases h2x : x < 2 * m
          · have : x ∈ A₂ ∩ M := Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
            exact (Finset.mem_inter.mp (h2.symm ▸ this)).1
          · have : x ∈ A₂ ∩ Z := Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr ⟨by omega, hxn⟩⟩
            exact (Finset.mem_inter.mp (hZ_eq.symm ▸ this)).1
    · rintro ⟨S, B, T⟩ hSBT
      simp only [target, Finset.mem_sigma, S0, Finset.mem_filter, Finset.mem_powerset,
        Finset.mem_product] at hSBT
      rcases hSBT with ⟨⟨hS_sub, h0S⟩, hB_sub, hT_sub⟩
      let A := S.image (· + m) ∪ B ∪ T.image (· + 2 * m)
      have hAW : A ∩ W = S.image (· + m) := by
        ext x
        simp only [A, W, Finset.mem_inter, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
        constructor
        · rintro ⟨(⟨u, hu, rfl⟩ | hxB) | ⟨v, hv, rfl⟩, hxlo, hxhi⟩
          · exact ⟨u, hu, rfl⟩
          · have := Finset.mem_Icc.mp (hB_sub hxB); omega
          · omega
        · rintro ⟨u, hu, rfl⟩
          have := Finset.mem_Icc.mp (hS_sub hu)
          exact ⟨Or.inl (Or.inl ⟨u, hu, rfl⟩), by omega, by omega⟩
      have hAM : A ∩ M = B := by
        ext x
        simp only [A, M, Finset.mem_inter, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
        constructor
        · rintro ⟨(⟨u, hu, rfl⟩ | hxB) | ⟨v, hv, rfl⟩, hxlo, hxhi⟩
          · have := Finset.mem_Icc.mp (hS_sub hu); omega
          · exact hxB
          · omega
        · intro hxB
          have := Finset.mem_Icc.mp (hB_sub hxB)
          exact ⟨Or.inl (Or.inr hxB), this⟩
      have hAZ : A ∩ Z = T.image (· + 2 * m) := by
        ext x
        simp only [A, Z, Finset.mem_inter, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
        constructor
        · rintro ⟨(⟨u, hu, rfl⟩ | hxB) | ⟨v, hv, rfl⟩, hxlo, hxhi⟩
          · have := Finset.mem_Icc.mp (hS_sub hu); omega
          · have := Finset.mem_Icc.mp (hB_sub hxB); omega
          · exact ⟨v, hv, rfl⟩
        · rintro ⟨v, hv, rfl⟩
          have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp (hT_sub hv)).1
          exact ⟨Or.inr ⟨v, hv, rfl⟩, by omega, by omega⟩
      refine ⟨A, ?_, ?_⟩
      · simp only [minFiberSF, sumFreeSets, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · intro x hx
          simp only [A, Finset.mem_union, Finset.mem_image] at hx
          rcases hx with (⟨u, hu, rfl⟩ | hxB) | ⟨v, hv, rfl⟩
          · have := Finset.mem_Icc.mp (hS_sub hu); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · have := Finset.mem_Icc.mp (hB_sub hxB); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp (hT_sub hv)).1
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro x hx y hy hxy
          have hxm : m ≤ x := by
            simp only [A, Finset.mem_union, Finset.mem_image] at hx
            rcases hx with (⟨u, hu, rfl⟩ | hxB) | ⟨v, hv, rfl⟩
            · omega
            · have := Finset.mem_Icc.mp (hB_sub hxB); omega
            · omega
          have hym : m ≤ y := by
            simp only [A, Finset.mem_union, Finset.mem_image] at hy
            rcases hy with (⟨u, hu, rfl⟩ | hyB) | ⟨v, hv, rfl⟩
            · omega
            · have := Finset.mem_Icc.mp (hB_sub hyB); omega
            · omega
          have hxyZ : x + y ∈ A ∩ Z := by
            refine Finset.mem_inter.mpr ⟨hxy, Finset.mem_Icc.mpr ⟨by omega, ?_⟩⟩
            simp only [A, Finset.mem_union, Finset.mem_image] at hxy
            rcases hxy with (⟨u, hu, hEq⟩ | hB) | ⟨v, hv, hEq⟩
            · have := Finset.mem_Icc.mp (hS_sub hu); omega
            · have := Finset.mem_Icc.mp (hB_sub hB); omega
            · have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp (hT_sub hv)).1; omega
          have hxyn : x + y ≤ n := (Finset.mem_Icc.mp (Finset.mem_inter.mp hxyZ).2).2
          have hxW : x ∈ A ∩ W := Finset.mem_inter.mpr ⟨hx, Finset.mem_Icc.mpr ⟨hxm, by omega⟩⟩
          have hyW : y ∈ A ∩ W := Finset.mem_inter.mpr ⟨hy, Finset.mem_Icc.mpr ⟨hym, by omega⟩⟩
          rw [hAW] at hxW hyW
          rw [hAZ] at hxyZ
          rcases Finset.mem_image.mp hxW with ⟨u₁, hu₁, rfl⟩
          rcases Finset.mem_image.mp hyW with ⟨u₂, hu₂, rfl⟩
          rcases Finset.mem_image.mp hxyZ with ⟨v, hv, hvEq⟩
          have hv_mem := Finset.mem_sdiff.mp (hT_sub hv)
          apply hv_mem.2
          rw [Finset.mem_filter]
          refine ⟨?_, (Finset.mem_Icc.mp hv_mem.1).2⟩
          have : u₁ + u₂ = v := by omega
          exact this ▸ Finset.add_mem_add hu₁ hu₂
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, h0S, by omega⟩))
        · intro x hx
          simp only [A, Finset.mem_union, Finset.mem_image] at hx
          rcases hx with (⟨u, hu, rfl⟩ | hxB) | ⟨v, hv, rfl⟩
          · omega
          · have := Finset.mem_Icc.mp (hB_sub hxB); omega
          · omega
      · have hS_eq : (A ∩ W).image (· - m) = S := by
          rw [hAW, Finset.image_image]
          have hid : (fun x ↦ x - m) ∘ (fun x ↦ x + m) = id := by
            funext u; simp [Function.comp]
          rw [hid, Finset.image_id]
        have hT_eq : (A ∩ Z).image (· - 2 * m) = T := by
          rw [hAZ, Finset.image_image]
          have hid : (fun x ↦ x - 2 * m) ∘ (fun x ↦ x + 2 * m) = id := by
            funext v; simp [Function.comp]
          rw [hid, Finset.image_id]
        refine Sigma.ext hS_eq ?_
        rw [heq_eq_eq]
        exact Prod.ext hAM hT_eq
  rw [hcard_bij]
  simp only [target, Finset.card_sigma, Finset.card_product, Finset.card_powerset]
  have hM_card : M.card = m - K - 1 := by
    simp only [M, Nat.card_Icc]
    omega
  rw [Nat.cast_sum, Finset.sum_div]
  unfold w
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSS_sub : (S + S).filter (· ≤ K) ⊆ Finset.Icc 0 K := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le x, (Finset.mem_filter.mp hx).2⟩
  have hSS_le : ((S + S).filter (· ≤ K)).card ≤ K + 1 := by
    simpa [Nat.card_Icc] using Finset.card_le_card hSS_sub
  have hdiff_card : (Finset.Icc 0 K \ (S + S).filter (· ≤ K)).card =
      K + 1 - ((S + S).filter (· ≤ K)).card := by
    rw [Finset.card_sdiff_of_subset hSS_sub, Nat.card_Icc]; omega
  rw [hM_card, hdiff_card]
  push_cast
  have h2pos : (0 : ℝ) < 2 := by norm_num
  set t := ((S + S).filter (· ≤ K)).card
  have hexp_nat : (m - K - 1) + (K + 1 - t) = m - t := by omega
  have h1 : (2 : ℝ) ^ (m - K - 1) * (2 : ℝ) ^ (K + 1 - t) =
      (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (-(t : ℝ)) := by
    rw [← pow_add, hexp_nat, ← Real.rpow_natCast, ← Real.rpow_add h2pos]
    congr 1
    have htm : t ≤ m := by omega
    rw [Nat.cast_sub htm]
    ring
  rw [h1, mul_div_right_comm, ← Real.rpow_sub h2pos]
  congr 2
  rw [hn]
  push_cast
  ring

/-- Partition of `upperThirdSF n` into subsets of `(n/2, n]` and fibers `minFiberSF n m`. -/
lemma upperThirdSF_card_eq (n : ℕ) :
    (upperThirdSF n).card =
      2 ^ (n - n / 2) + ∑ m ∈ Finset.Icc (n / 3 + 1) (n / 2), (minFiberSF n m).card := by
  let top := (Finset.Ioc (n / 2) n).powerset
  let bot := (Finset.Icc (n / 3 + 1) (n / 2)).biUnion (minFiberSF n)
  have hEq : upperThirdSF n = top ∪ bot := by
    ext A
    simp only [upperThirdSF, sumFreeSets, top, bot, minFiberSF, Finset.mem_union,
      Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hA_sub, hA_sf⟩, h3⟩
      by_cases htop : ∀ x ∈ A, n / 2 < x
      · left
        intro x hx
        exact Finset.mem_Ioc.mpr ⟨htop x hx, (Finset.mem_Icc.mp (hA_sub hx)).2⟩
      · right
        push Not at htop
        rcases htop with ⟨x₀, hx₀, hx₀le⟩
        have hne : A.Nonempty := ⟨x₀, hx₀⟩
        let m := A.min' hne
        have hmA : m ∈ A := Finset.min'_mem A hne
        have hm_le : ∀ x ∈ A, m ≤ x := fun x hx ↦ Finset.min'_le A x hx
        have h3m : n + 1 ≤ 3 * m := h3 m hmA
        have hm_le_half : m ≤ n / 2 := (hm_le x₀ hx₀).trans hx₀le
        refine ⟨m, ⟨by omega, hm_le_half⟩, ⟨hA_sub, hA_sf⟩, hmA, hm_le⟩
    · rintro (htop | ⟨m, ⟨hm1, hm2⟩, ⟨hA_sub, hA_sf⟩, hmA, hmin⟩)
      · refine ⟨⟨fun x hx ↦ ?_, fun a ha b hb hab ↦ ?_⟩, fun x hx ↦ ?_⟩
        · have hx1 := Finset.mem_Ioc.mp (htop hx)
          exact Finset.mem_Icc.mpr ⟨by omega, hx1.2⟩
        · have ha1 := Finset.mem_Ioc.mp (htop ha)
          have hb1 := Finset.mem_Ioc.mp (htop hb)
          have hab1 := Finset.mem_Ioc.mp (htop hab)
          omega
        · have hx1 := Finset.mem_Ioc.mp (htop hx)
          omega
      · refine ⟨⟨hA_sub, hA_sf⟩, fun x hx ↦ ?_⟩
        have := hmin x hx
        omega
  have hdisj_tb : Disjoint top bot := by
    rw [Finset.disjoint_left]
    intro A hAtop hAbot
    simp only [top, bot, minFiberSF, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_Icc] at hAtop hAbot
    rcases hAbot with ⟨m, ⟨_, hm2⟩, _, hmA, _⟩
    have := Finset.mem_Ioc.mp (hAtop hmA)
    omega
  have hdisj_bot : (Finset.Icc (n / 3 + 1) (n / 2) : Set ℕ).PairwiseDisjoint (minFiberSF n) := by
    intro m₁ _ m₂ _ hne
    change Disjoint (minFiberSF n m₁) (minFiberSF n m₂)
    rw [Finset.disjoint_left]
    intro A h1 h2
    simp only [minFiberSF, Finset.mem_filter] at h1 h2
    have le1 : m₁ ≤ m₂ := h1.2.2 m₂ h2.2.1
    have le2 : m₂ ≤ m₁ := h2.2.2 m₁ h1.2.1
    exact hne (le_antisymm le1 le2)
  rw [hEq, Finset.card_union_of_disjoint hdisj_tb, Finset.card_biUnion hdisj_bot]
  simp only [top, Finset.card_powerset, Nat.card_Ioc]

/-- Exact normalized count of `upperThirdSF (2 * q)`. -/
lemma upperThirdSF_even_div (q : ℕ) :
    ((upperThirdSF (2 * q)).card : ℝ) / (2 : ℝ) ^ (q : ℝ) =
      1 + ∑ k ∈ Finset.range ((q + 2) / 3), w (2 * k) := by
  have h1 := upperThirdSF_card_eq (2 * q)
  rw [h1]
  have hhalf : 2 * q - 2 * q / 2 = q := by omega
  rw [hhalf, Nat.cast_add, add_div]
  have hfirst : ((2 ^ q : ℕ) : ℝ) / (2 : ℝ) ^ (q : ℝ) = 1 := by
    rw [Real.rpow_natCast]; push_cast; exact div_self (by positivity)
  rw [hfirst, Nat.cast_sum, Finset.sum_div]
  congr 1
  refine Finset.sum_bij (fun m _ ↦ q - m) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢
    omega
  · intro m₁ hm₁ m₂ hm₂ hEq
    simp only [Finset.mem_Icc] at hm₁ hm₂
    omega
  · intro k hk
    simp only [Finset.mem_range] at hk
    refine ⟨q - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    have hconv : (2 : ℝ) ^ (q : ℝ) = (2 : ℝ) ^ (((2 * q : ℕ) : ℝ) / 2) := by
      congr 1; push_cast; ring
    rw [hconv, minFiberSF_card_div_eq_w (by omega) (by omega)]
    congr 1; omega

/-- Exact normalized count of `upperThirdSF (2 * q + 1)`. -/
lemma upperThirdSF_odd_div (q : ℕ) :
    ((upperThirdSF (2 * q + 1)).card : ℝ) / (2 : ℝ) ^ (((2 * q + 1 : ℕ) : ℝ) / 2) =
      Real.sqrt 2 + ∑ k ∈ Finset.range ((q + 1) / 3), w (2 * k + 1) := by
  have h1 := upperThirdSF_card_eq (2 * q + 1)
  rw [h1]
  have hhalf : 2 * q + 1 - (2 * q + 1) / 2 = q + 1 := by omega
  rw [hhalf, Nat.cast_add, add_div]
  have hfirst : ((2 ^ (q + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (((2 * q + 1 : ℕ) : ℝ) / 2) =
      Real.sqrt 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.sqrt_eq_rpow]
    congr 1
    push_cast
    ring
  rw [hfirst, Nat.cast_sum, Finset.sum_div]
  congr 1
  refine Finset.sum_bij (fun m _ ↦ q - m) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢
    omega
  · intro m₁ hm₁ m₂ hm₂ hEq
    simp only [Finset.mem_Icc] at hm₁ hm₂
    omega
  · intro k hk
    simp only [Finset.mem_range] at hk
    refine ⟨q - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    rw [minFiberSF_card_div_eq_w (by omega) (by omega)]
    congr 1; omega

/-! ### Exponential decay of `w K` -/

/-- For any finite set `U` and subset `Q ⊆ U`,
`∑_{S₂ ⊆ U} 2 ^ (-|S₂ \ Q|) = 2 ^ |Q| * (3/2) ^ (|U| - |Q|)`. -/
lemma sum_powerset_sdiff_weight {α : Type*} [DecidableEq α] (U Q : Finset α) (hQU : Q ⊆ U) :
    ∑ S₂ ∈ U.powerset, (2 : ℝ) ^ (-(((S₂ \ Q).card : ℝ))) =
      (2 : ℝ) ^ Q.card * ((3 : ℝ) / 2) ^ (U.card - Q.card) := by
  have hbij : ∑ S₂ ∈ U.powerset, (2 : ℝ) ^ (-(((S₂ \ Q).card : ℝ))) =
      ∑ p ∈ Q.powerset ×ˢ (U \ Q).powerset, (2 : ℝ) ^ (-((p.2.card : ℝ))) := by
    refine Finset.sum_bij (fun S₂ _ ↦ (S₂ ∩ Q, S₂ \ Q)) ?_ ?_ ?_ ?_
    · intro S₂ hS₂
      rw [Finset.mem_powerset] at hS₂
      exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hS₂ subset_rfl)⟩
    · intro S₁ _ S₂ _ hEq
      simp only [Prod.mk.injEq] at hEq
      ext x
      by_cases hx : x ∈ Q
      · simpa [Finset.mem_inter, hx] using Finset.ext_iff.mp hEq.1 x
      · simpa [Finset.mem_sdiff, hx] using Finset.ext_iff.mp hEq.2 x
    · rintro ⟨A, B⟩ hAB
      simp only [Finset.mem_product, Finset.mem_powerset] at hAB
      refine ⟨A ∪ B, Finset.mem_powerset.mpr
        (Finset.union_subset (hAB.1.trans hQU) (hAB.2.trans Finset.sdiff_subset)), ?_⟩
      ext x
      · simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hxA | hxB, hxQ⟩
          · exact hxA
          · exact absurd hxQ (Finset.mem_sdiff.mp (hAB.2 hxB)).2
        · intro hxA
          exact ⟨Or.inl hxA, hAB.1 hxA⟩
      · simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxA | hxB, hxQ⟩
          · exact absurd (hAB.1 hxA) hxQ
          · exact hxB
        · intro hxB
          exact ⟨Or.inr hxB, (Finset.mem_sdiff.mp (hAB.2 hxB)).2⟩
    · intro S₂ _
      rfl
  rw [hbij, Finset.sum_product]
  dsimp only
  rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
  have hsum2 : ∑ B ∈ (U \ Q).powerset, (2 : ℝ) ^ (-((B.card : ℝ))) =
      ((3 : ℝ) / 2) ^ (U \ Q).card := by
    have hpow : ∀ B : Finset α, (2 : ℝ) ^ (-((B.card : ℝ))) = ((1 : ℝ) / 2) ^ B.card := by
      intro B
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    simp_rw [hpow]
    rw [Finset.sum_powerset_apply_card (f := fun k ↦ ((1 : ℝ) / 2) ^ k)]
    have hbin := add_pow ((1 : ℝ) / 2) 1 (U \ Q).card
    have h32 : (1 : ℝ) / 2 + 1 = 3 / 2 := by norm_num
    rw [h32] at hbin
    rw [hbin]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  rw [hsum2, Finset.card_sdiff_of_subset hQU]
  push_cast
  rfl

/-- Refined weight sum over `U.powerset` when `L` gives pairwise disjoint pairs
`{x, x + a} ⊆ U` with `x + a ∉ Q`. Each pair saves at least a factor `8 / 9`. -/
lemma sum_powerset_with_step_pairs (U Q : Finset ℕ) (hQU : Q ⊆ U) (a : ℕ) (ha : 0 < a)
    (L : Finset ℕ)
    (hL_sub : ∀ x ∈ L, x ∈ U ∧ x + a ∈ U)
    (hL_notQ : ∀ x ∈ L, x + a ∉ Q)
    (hL_disj : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ({x, x + a} : Finset ℕ) ∩ {y, y + a} = ∅) :
    ∑ S₂ ∈ U.powerset,
      (2 : ℝ) ^ (-(((((S₂ ∪ S₂.image (· + a)) ∩ U) \ Q).card : ℝ))) ≤
      ((8 : ℝ) / 9) ^ L.card * ((2 : ℝ) ^ Q.card * ((3 : ℝ) / 2) ^ (U.card - Q.card)) := by
  induction L using Finset.induction_on generalizing U Q with
  | empty =>
    simp only [Finset.card_empty, pow_zero, one_mul]
    calc ∑ S₂ ∈ U.powerset,
          (2 : ℝ) ^ (-(((((S₂ ∪ S₂.image (· + a)) ∩ U) \ Q).card : ℝ)))
        ≤ ∑ S₂ ∈ U.powerset, (2 : ℝ) ^ (-(((S₂ \ Q).card : ℝ))) := by
          refine Finset.sum_le_sum fun S₂ hS₂ ↦ ?_
          rw [Finset.mem_powerset] at hS₂
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          rw [neg_le_neg_iff]
          exact_mod_cast Finset.card_le_card fun z hz ↦ by
            rcases Finset.mem_sdiff.mp hz with ⟨hzS, hzQ⟩
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hzS, hS₂ hzS⟩, hzQ⟩
      _ = (2 : ℝ) ^ Q.card * ((3 : ℝ) / 2) ^ (U.card - Q.card) :=
          sum_powerset_sdiff_weight U Q hQU
  | @insert x L hxL ih =>
    let pair : Finset ℕ := {x, x + a}
    have hpair_sub : pair ⊆ U := by
      intro z hz
      simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz
      · rw [hz]; exact (hL_sub x (Finset.mem_insert_self x L)).1
      · rw [hz]; exact (hL_sub x (Finset.mem_insert_self x L)).2
    have hpair_card : pair.card = 2 := by
      rw [Finset.card_pair (by omega)]
    let U' := U \ pair
    let Q' := Q \ pair
    have hQ'U' : Q' ⊆ U' := Finset.sdiff_subset_sdiff hQU subset_rfl
    have hL_sub' : ∀ y ∈ L, y ∈ U' ∧ y + a ∈ U' := by
      intro y hy
      have hsubU := hL_sub y (Finset.mem_insert_of_mem hy)
      have hdisj := hL_disj x (Finset.mem_insert_self x L) y (Finset.mem_insert_of_mem hy)
        (fun h ↦ hxL (h ▸ hy))
      constructor
      · refine Finset.mem_sdiff.mpr ⟨hsubU.1, fun hmem ↦ ?_⟩
        have : y ∈ ({x, x + a} : Finset ℕ) ∩ {y, y + a} :=
          Finset.mem_inter.mpr ⟨hmem, Finset.mem_insert_self y _⟩
        rw [hdisj] at this; exact Finset.notMem_empty y this
      · refine Finset.mem_sdiff.mpr ⟨hsubU.2, fun hmem ↦ ?_⟩
        have : y + a ∈ ({x, x + a} : Finset ℕ) ∩ {y, y + a} :=
          Finset.mem_inter.mpr ⟨hmem, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
        rw [hdisj] at this; exact Finset.notMem_empty (y + a) this
    have hL_notQ' : ∀ y ∈ L, y + a ∉ Q' := fun y hy h ↦
      hL_notQ y (Finset.mem_insert_of_mem hy) (Finset.mem_sdiff.mp h).1
    have hL_disj' : ∀ y ∈ L, ∀ z ∈ L, y ≠ z → ({y, y + a} : Finset ℕ) ∩ {z, z + a} = ∅ :=
      fun y hy z hz hne ↦ hL_disj y (Finset.mem_insert_of_mem hy) z (Finset.mem_insert_of_mem hz) hne
    let fPair : Finset ℕ → ℝ := fun A ↦
      (2 : ℝ) ^ (-(((((A ∪ A.image (· + a)) ∩ pair) \ Q).card : ℝ)))
    let fRest : Finset ℕ → ℝ := fun B ↦
      (2 : ℝ) ^ (-(((((B ∪ B.image (· + a)) ∩ U') \ Q').card : ℝ)))
    have hstep_le : ∑ S₂ ∈ U.powerset,
          (2 : ℝ) ^ (-(((((S₂ ∪ S₂.image (· + a)) ∩ U) \ Q).card : ℝ))) ≤
        (∑ A ∈ pair.powerset, fPair A) * (∑ B ∈ U'.powerset, fRest B) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      have hbij : ∑ S₂ ∈ U.powerset,
            (2 : ℝ) ^ (-(((((S₂ ∪ S₂.image (· + a)) ∩ U) \ Q).card : ℝ))) ≤
          ∑ S₂ ∈ U.powerset, fPair (S₂ ∩ pair) * fRest (S₂ \ pair) := by
        refine Finset.sum_le_sum fun S₂ hS₂ ↦ ?_
        dsimp only [fPair, fRest]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        rw [← neg_add, neg_le_neg_iff]
        norm_cast
        let E1 := (((S₂ ∩ pair) ∪ (S₂ ∩ pair).image (· + a)) ∩ pair) \ Q
        let E2 := (((S₂ \ pair) ∪ (S₂ \ pair).image (· + a)) ∩ U') \ Q'
        have hdisjE : Disjoint E1 E2 := by
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          have h1 : z ∈ pair := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hz1).1).2
          have h2 : z ∈ U' := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hz2).1).2
          exact (Finset.mem_sdiff.mp h2).2 h1
        have hsubE : E1 ∪ E2 ⊆ ((S₂ ∪ S₂.image (· + a)) ∩ U) \ Q := by
          refine Finset.union_subset ?_ ?_
          · intro z hz
            rcases Finset.mem_sdiff.mp hz with ⟨hz1, hzQ⟩
            rcases Finset.mem_inter.mp hz1 with ⟨hzA, hzP⟩
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨?_, hpair_sub hzP⟩, hzQ⟩
            rcases Finset.mem_union.mp hzA with h | h
            · exact Finset.mem_union_left _ (Finset.mem_inter.mp h).1
            · rcases Finset.mem_image.mp h with ⟨u, hu, rfl⟩
              exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_inter.mp hu).1)
          · intro z hz
            rcases Finset.mem_sdiff.mp hz with ⟨hz1, hzQ'⟩
            rcases Finset.mem_inter.mp hz1 with ⟨hzB, hzU'⟩
            have hzU : z ∈ U := (Finset.mem_sdiff.mp hzU').1
            have hznotP : z ∉ pair := (Finset.mem_sdiff.mp hzU').2
            have hzQ : z ∉ Q := fun hQ ↦ hzQ' (Finset.mem_sdiff.mpr ⟨hQ, hznotP⟩)
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨?_, hzU⟩, hzQ⟩
            rcases Finset.mem_union.mp hzB with h | h
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp h).1
            · rcases Finset.mem_image.mp h with ⟨u, hu, rfl⟩
              exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mp hu).1)
        rw [← Finset.card_union_of_disjoint hdisjE]
        exact Finset.card_le_card hsubE
      refine hbij.trans_eq ?_
      refine Finset.sum_bij (fun S₂ _ ↦ (S₂ ∩ pair, S₂ \ pair)) ?_ ?_ ?_ ?_
      · intro S₂ hS₂
        rw [Finset.mem_powerset] at hS₂
        exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hS₂ subset_rfl)⟩
      · intro S₁ _ S₂ _ hEq
        simp only [Prod.mk.injEq] at hEq
        ext z
        by_cases hz : z ∈ pair
        · simpa [Finset.mem_inter, hz] using Finset.ext_iff.mp hEq.1 z
        · simpa [Finset.mem_sdiff, hz] using Finset.ext_iff.mp hEq.2 z
      · rintro ⟨A, B⟩ hAB
        simp only [Finset.mem_product, Finset.mem_powerset] at hAB
        refine ⟨A ∪ B, Finset.mem_powerset.mpr
          (Finset.union_subset (hAB.1.trans hpair_sub) (hAB.2.trans Finset.sdiff_subset)), ?_⟩
        ext z
        · simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hzA | hzB, hzP⟩
            · exact hzA
            · exact absurd hzP (Finset.mem_sdiff.mp (hAB.2 hzB)).2
          · intro hzA; exact ⟨Or.inl hzA, hAB.1 hzA⟩
        · simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hzA | hzB, hzP⟩
            · exact absurd (hAB.1 hzA) hzP
            · exact hzB
          · intro hzB; exact ⟨Or.inr hzB, (Finset.mem_sdiff.mp (hAB.2 hzB)).2⟩
      · intro S₂ _; rfl
    have hxa_notQ : x + a ∉ Q := hL_notQ x (Finset.mem_insert_self x L)
    have hpair_pow : pair.powerset = {∅, {x + a}, {x}, {x, x + a}} := by
      ext A
      simp only [pair, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hA
        by_cases hx : x ∈ A <;> by_cases hxa : x + a ∈ A
        · right; right; right; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun hz ↦ by simpa using hA hz, fun hz ↦ by rcases hz with rfl | rfl <;> assumption⟩
        · right; right; left; ext z; simp only [Finset.mem_singleton]
          exact ⟨fun hz ↦ by rcases Finset.mem_insert.mp (hA hz) with rfl | hz'
                             · rfl
                             · exact absurd (Finset.mem_singleton.mp hz' ▸ hz) hxa,
                 fun hz ↦ hz ▸ hx⟩
        · right; left; ext z; simp only [Finset.mem_singleton]
          exact ⟨fun hz ↦ by rcases Finset.mem_insert.mp (hA hz) with rfl | hz'
                             · exact absurd hz hx
                             · exact Finset.mem_singleton.mp hz',
                 fun hz ↦ hz ▸ hxa⟩
        · left; ext z; simp only [Finset.notMem_empty, iff_false]
          intro hz
          rcases Finset.mem_insert.mp (hA hz) with rfl | hz'
          · exact hx hz
          · exact hxa (Finset.mem_singleton.mp hz' ▸ hz)
      · rintro (rfl | rfl | rfl | rfl) <;> intro z hz <;> simp_all
    have hfPair_empty : fPair ∅ = 1 := by simp [fPair]
    have hfPair_xa : fPair {x + a} = (1 : ℝ) / 2 := by
      have hset : ((({x + a} ∪ ({x + a} : Finset ℕ).image (· + a)) ∩ pair) \ Q) = {x + a} := by
        ext z
        simp only [pair, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union, Finset.mem_image,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨rfl | ⟨u, rfl, rfl⟩, hP⟩, _⟩
          · rfl
          · rcases hP with h | h <;> omega
        · rintro rfl
          exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, hxa_notQ⟩
      dsimp only [fPair]
      rw [hset]
      norm_num
    have hfactor : ∑ A ∈ pair.powerset, fPair A ≤
        ((8 : ℝ) / 9) * ((2 : ℝ) ^ (Q.card - Q'.card) *
          ((3 : ℝ) / 2) ^ ((U.card - Q.card) - (U'.card - Q'.card))) := by
      have hne1 : (∅ : Finset ℕ) ∉ ({({x + a} : Finset ℕ), {x}, {x, x + a}} : Finset (Finset ℕ)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Finset.empty_ne_singleton _, Finset.empty_ne_singleton _,
          fun h ↦ Finset.notMem_empty x (h ▸ Finset.mem_insert_self _ _)⟩
      have hne2 : ({x + a} : Finset ℕ) ∉ ({({x} : Finset ℕ), {x, x + a}} : Finset (Finset ℕ)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have : x + a ∈ ({x} : Finset ℕ) := h ▸ Finset.mem_singleton_self _
          simp at this; omega
        · have : x ∈ ({x + a} : Finset ℕ) := h.symm ▸ Finset.mem_insert_self _ _
          simp at this; omega
      have hne3 : ({x} : Finset ℕ) ∉ ({({x, x + a} : Finset ℕ)} : Finset (Finset ℕ)) := by
        simp only [Finset.mem_singleton]
        intro h
        have : x + a ∈ ({x} : Finset ℕ) := h.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp at this; omega
      rw [hpair_pow, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3,
        Finset.sum_singleton, hfPair_empty, hfPair_xa]
      have hU'_card : U'.card = U.card - 2 := by
        rw [Finset.card_sdiff_of_subset hpair_sub, hpair_card]
      have hU_ge : 2 ≤ U.card := hpair_card ▸ Finset.card_le_card hpair_sub
      by_cases hxQ : x ∈ Q
      · have hQ'_card : Q'.card = Q.card - 1 := by
          have : Q' = Q.erase x := by
            ext z; simp only [Q', pair, Finset.mem_sdiff, Finset.mem_erase,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hzQ, hnot⟩
              exact ⟨fun h ↦ hnot (Or.inl h), hzQ⟩
            · rintro ⟨hne, hzQ⟩
              exact ⟨hzQ, by rintro (rfl | rfl); exact hne rfl; exact hxa_notQ hzQ⟩
          rw [this, Finset.card_erase_of_mem hxQ]
        have hQ_pos : 1 ≤ Q.card := Finset.card_pos.mpr ⟨x, hxQ⟩
        have hUQ_ge : 1 ≤ U.card - Q.card := by
          have : Q.card ≤ U.card - 1 := by
            have hsub' : Q ⊆ U.erase (x + a) := by
              intro z hz
              exact Finset.mem_erase.mpr ⟨fun h ↦ hxa_notQ (h ▸ hz), hQU hz⟩
            have := Finset.card_le_card hsub'
            rw [Finset.card_erase_of_mem (hL_sub x (Finset.mem_insert_self x L)).2] at this
            exact this
          omega
        have hfPair_x : fPair {x} = (1 : ℝ) / 2 := by
          have hset : ((({x} ∪ ({x} : Finset ℕ).image (· + a)) ∩ pair) \ Q) = {x + a} := by
            ext z
            simp only [pair, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union,
              Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨rfl | ⟨u, rfl, rfl⟩, _⟩, hzQ⟩
              · exact absurd hxQ hzQ
              · rfl
            · rintro rfl
              exact ⟨⟨Or.inr ⟨x, rfl, rfl⟩, Or.inr rfl⟩, hxa_notQ⟩
          dsimp only [fPair]
          rw [hset]
          norm_num
        have hfPair_both : fPair {x, x + a} = (1 : ℝ) / 2 := by
          have hset : ((({x, x + a} ∪ ({x, x + a} : Finset ℕ).image (· + a)) ∩ pair) \ Q) = {x + a} := by
            ext z
            simp only [pair, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union,
              Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨_, rfl | rfl⟩, hzQ⟩
              · exact absurd hxQ hzQ
              · rfl
            · rintro rfl
              exact ⟨⟨Or.inl (Or.inr rfl), Or.inr rfl⟩, hxa_notQ⟩
          dsimp only [fPair]
          rw [hset]
          norm_num
        rw [hfPair_x, hfPair_both, hQ'_card, hU'_card]
        have he1 : Q.card - (Q.card - 1) = 1 := by omega
        have he2 : U.card - Q.card - (U.card - 2 - (Q.card - 1)) = 1 := by omega
        rw [he1, he2]
        norm_num
      · have hQ'_eq : Q' = Q := by
          ext z; simp only [Q', pair, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h ↦ h.1, fun hzQ ↦ ⟨hzQ, by rintro (rfl | rfl); exact hxQ hzQ; exact hxa_notQ hzQ⟩⟩
        have hUQ_ge : 2 ≤ U.card - Q.card := by
          have hsub' : Q ⊆ U \ pair := by
            intro z hz
            refine Finset.mem_sdiff.mpr ⟨hQU hz, ?_⟩
            simp only [pair, Finset.mem_insert, Finset.mem_singleton]
            rintro (rfl | rfl)
            · exact hxQ hz
            · exact hxa_notQ hz
          have := Finset.card_le_card hsub'
          rw [Finset.card_sdiff_of_subset hpair_sub, hpair_card] at this
          omega
        have hfPair_x : fPair {x} = (1 : ℝ) / 4 := by
          have hset : ((({x} ∪ ({x} : Finset ℕ).image (· + a)) ∩ pair) \ Q) = pair := by
            ext z
            simp only [pair, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union,
              Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨_, hP⟩, _⟩; exact hP
            · rintro (rfl | rfl)
              · exact ⟨⟨Or.inl rfl, Or.inl rfl⟩, hxQ⟩
              · exact ⟨⟨Or.inr ⟨x, rfl, rfl⟩, Or.inr rfl⟩, hxa_notQ⟩
          dsimp only [fPair]
          rw [hset, hpair_card]
          norm_num [Real.rpow_neg]
        have hfPair_both : fPair {x, x + a} = (1 : ℝ) / 4 := by
          have hset : ((({x, x + a} ∪ ({x, x + a} : Finset ℕ).image (· + a)) ∩ pair) \ Q) = pair := by
            ext z
            simp only [pair, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union,
              Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨_, hP⟩, _⟩; exact hP
            · rintro (rfl | rfl)
              · exact ⟨⟨Or.inl (Or.inl rfl), Or.inl rfl⟩, hxQ⟩
              · exact ⟨⟨Or.inl (Or.inr rfl), Or.inr rfl⟩, hxa_notQ⟩
          dsimp only [fPair]
          rw [hset, hpair_card]
          norm_num [Real.rpow_neg]
        rw [hfPair_x, hfPair_both, hQ'_eq, hU'_card]
        have he1 : Q.card - Q.card = 0 := by omega
        have he2 : U.card - Q.card - (U.card - 2 - Q.card) = 2 := by omega
        rw [he1, he2]
        norm_num
    have hih := ih U' Q' hQ'U' hL_sub' hL_notQ' hL_disj'
    have hQ'_le : Q'.card ≤ Q.card := Finset.card_le_card Finset.sdiff_subset
    have hUQ'_le : U'.card - Q'.card ≤ U.card - Q.card := by
      have h1 : (U' \ Q').card ≤ (U \ Q).card :=
        Finset.card_le_card (fun z hz ↦ by
          rcases Finset.mem_sdiff.mp hz with ⟨hzU', hzQ'⟩
          exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hzU').1,
            fun hQ ↦ hzQ' (Finset.mem_sdiff.mpr ⟨hQ, (Finset.mem_sdiff.mp hzU').2⟩)⟩)
      rwa [Finset.card_sdiff_of_subset hQ'U', Finset.card_sdiff_of_subset hQU] at h1
    calc ∑ S₂ ∈ U.powerset,
          (2 : ℝ) ^ (-(((((S₂ ∪ S₂.image (· + a)) ∩ U) \ Q).card : ℝ)))
        ≤ (∑ A ∈ pair.powerset, fPair A) * (∑ B ∈ U'.powerset, fRest B) := hstep_le
      _ ≤ (((8 : ℝ) / 9) * ((2 : ℝ) ^ (Q.card - Q'.card) *
            ((3 : ℝ) / 2) ^ ((U.card - Q.card) - (U'.card - Q'.card)))) *
          (((8 : ℝ) / 9) ^ L.card * ((2 : ℝ) ^ Q'.card * ((3 : ℝ) / 2) ^ (U'.card - Q'.card))) := by
            refine mul_le_mul hfactor hih (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = ((8 : ℝ) / 9) ^ (insert x L).card *
            ((2 : ℝ) ^ Q.card * ((3 : ℝ) / 2) ^ (U.card - Q.card)) := by
            rw [Finset.card_insert_of_notMem hxL, pow_succ']
            have hp1 : (2 : ℝ) ^ (Q.card - Q'.card) * (2 : ℝ) ^ Q'.card = (2 : ℝ) ^ Q.card := by
              rw [← pow_add, Nat.sub_add_cancel hQ'_le]
            have hp2 : ((3 : ℝ) / 2) ^ ((U.card - Q.card) - (U'.card - Q'.card)) *
                ((3 : ℝ) / 2) ^ (U'.card - Q'.card) = ((3 : ℝ) / 2) ^ (U.card - Q.card) := by
              rw [← pow_add, Nat.sub_add_cancel hUQ'_le]
            calc ((8 : ℝ) / 9) * ((2 : ℝ) ^ (Q.card - Q'.card) *
                  ((3 : ℝ) / 2) ^ ((U.card - Q.card) - (U'.card - Q'.card))) *
                (((8 : ℝ) / 9) ^ L.card * ((2 : ℝ) ^ Q'.card * ((3 : ℝ) / 2) ^ (U'.card - Q'.card)))
                = ((8 : ℝ) / 9 * ((8 : ℝ) / 9) ^ L.card) *
                  (((2 : ℝ) ^ (Q.card - Q'.card) * (2 : ℝ) ^ Q'.card) *
                   (((3 : ℝ) / 2) ^ ((U.card - Q.card) - (U'.card - Q'.card)) *
                    ((3 : ℝ) / 2) ^ (U'.card - Q'.card))) := by ring
              _ = ((8 : ℝ) / 9 * ((8 : ℝ) / 9) ^ L.card) *
                  ((2 : ℝ) ^ Q.card * ((3 : ℝ) / 2) ^ (U.card - Q.card)) := by rw [hp1, hp2]

/-- In an interval `Ioc M₁ K` of length `M₂ = K - M₁`, for any `1 ≤ a ≤ M₂ / 2`,
there exist at least `M₂ / 3` pairwise disjoint pairs `{x, x + a} ⊆ Ioc M₁ K`. -/
lemma exists_disjoint_step_pairs (M₁ K a : ℕ) (ha1 : 1 ≤ a) (ha2 : 2 * a ≤ K - M₁) :
    ∃ L : Finset ℕ,
      (K - M₁) / 3 ≤ L.card ∧
      (∀ x ∈ L, x ∈ Finset.Ioc M₁ K ∧ x + a ∈ Finset.Ioc M₁ K) ∧
      (∀ x ∈ L, ∀ y ∈ L, x ≠ y → ({x, x + a} : Finset ℕ) ∩ {y, y + a} = ∅) := by
  let L := (Finset.Ioc M₁ K).filter (fun x ↦ x + a ≤ K ∧ ((x - (M₁ + 1)) / a) % 2 = 0)
  refine ⟨L, ?_, ?_, ?_⟩
  · set M₂ := K - M₁
    set q := M₂ / (2 * a)
    set rem := M₂ % (2 * a)
    have hq : 1 ≤ q := Nat.div_pos ha2 (by omega)
    have hM₂ : M₂ = q * (2 * a) + rem := by
      rw [mul_comm]; exact (Nat.div_add_mod M₂ (2 * a)).symm
    have hM1K : M₁ + M₂ = K := by omega
    have hrem : rem < 2 * a := Nat.mod_lt M₂ (by omega)
    let mainBlock := (Finset.range q ×ˢ Finset.range a).image
      (fun p ↦ M₁ + 1 + 2 * a * p.1 + p.2)
    let tailBlock := (Finset.range (rem - a)).image
      (fun r ↦ M₁ + 1 + 2 * a * q + r)
    have hmain_sub : mainBlock ⊆ L := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨j, r⟩, hjr, rfl⟩
      simp only [Finset.mem_product, Finset.mem_range] at hjr
      simp only [L, Finset.mem_filter, Finset.mem_Ioc]
      have hdiv : (M₁ + 1 + 2 * a * j + r - (M₁ + 1)) / a = 2 * j := by
        have hsub : M₁ + 1 + 2 * a * j + r - (M₁ + 1) = r + a * (2 * j) := by ring_nf; omega
        rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hjr.2, zero_add]
      have hle_j : 2 * a * (j + 1) ≤ q * (2 * a) := by
        have : j + 1 ≤ q := hjr.1
        nlinarith
      refine ⟨⟨by omega, by nlinarith⟩, by nlinarith, by rw [hdiv]; omega⟩
    have htail_sub : tailBlock ⊆ L := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
      simp only [Finset.mem_range] at hr
      simp only [L, Finset.mem_filter, Finset.mem_Ioc]
      have hdiv : (M₁ + 1 + 2 * a * q + r - (M₁ + 1)) / a = 2 * q := by
        have hsub : M₁ + 1 + 2 * a * q + r - (M₁ + 1) = r + a * (2 * q) := by ring_nf; omega
        rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
      have hra : r + a < rem := by omega
      refine ⟨⟨by omega, by nlinarith⟩, by nlinarith, by rw [hdiv]; omega⟩
    have hdisj_mt : Disjoint mainBlock tailBlock := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨⟨j, r₁⟩, h1, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨r₂, h2, hEq⟩
      simp only [Finset.mem_product, Finset.mem_range] at h1 h2
      nlinarith
    have hcard_main : mainBlock.card = q * a := by
      rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
      intro ⟨j₁, r₁⟩ h1 ⟨j₂, r₂⟩ h2 hEq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
      dsimp only at hEq
      have hsub : 2 * a * j₁ + r₁ = 2 * a * j₂ + r₂ := by omega
      have hj : j₁ = j₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      subst hj
      exact Prod.ext rfl (by omega)
    have hcard_tail : tailBlock.card = rem - a := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]
    have hcardL : q * a + (rem - a) ≤ L.card := by
      rw [← hcard_main, ← hcard_tail, ← Finset.card_union_of_disjoint hdisj_mt]
      exact Finset.card_le_card (Finset.union_subset hmain_sub htail_sub)
    have h3 : M₂ ≤ 3 * (q * a + (rem - a)) := by
      by_cases hra : rem ≤ a
      · have : rem - a = 0 := by omega
        rw [this, add_zero]
        nlinarith
      · have hrem_eq : a + (rem - a) = rem := by omega
        nlinarith
    omega
  · intro x hx
    simp only [L, Finset.mem_filter, Finset.mem_Ioc] at hx
    exact ⟨Finset.mem_Ioc.mpr hx.1, Finset.mem_Ioc.mpr ⟨by omega, hx.2.1⟩⟩
  · intro x hx y hy hne
    simp only [L, Finset.mem_filter, Finset.mem_Ioc] at hx hy
    rw [Finset.eq_empty_iff_forall_notMem]
    intro z hz
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with ⟨rfl | rfl, hzy | hzy⟩
    · exact hne hzy
    · have h1 : (y + a - (M₁ + 1)) / a = (y - (M₁ + 1)) / a + 1 := by
        have : y + a - (M₁ + 1) = (y - (M₁ + 1)) + a := by omega
        rw [this, Nat.add_div_right _ (by omega)]
      rw [hzy] at hx
      omega
    · have h1 : (x + a - (M₁ + 1)) / a = (x - (M₁ + 1)) / a + 1 := by
        have : x + a - (M₁ + 1) = (x - (M₁ + 1)) + a := by omega
        rw [this, Nat.add_div_right _ (by omega)]
      rw [← hzy] at hy
      omega
    · exact hne (by omega)

/-- Exponential decay of the Cameron–Erdős fiber weight `w K`. -/
theorem w_le_exp_decay :
    ∃ C : ℝ, 0 < C ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ K : ℕ, w K ≤ C * ρ ^ K := by
  let ρ : ℝ := 999 / 1000
  have hρ_pos : 0 < ρ := by norm_num [ρ]
  have hρ_lt : ρ < 1 := by norm_num [ρ]
  have hlarge : ∀ K : ℕ, 1000 ≤ K → w K ≤ 10 * ρ ^ K := by
    intro K hK
    set M₁ := K / 2
    set M₂ := K - M₁
    have hM₁ : 500 ≤ M₁ := by omega
    have hM₂_ge : M₁ ≤ M₂ := by omega
    have hM₂_le : M₂ ≤ M₁ + 1 := by omega
    have hK_eq : M₁ + M₂ = K := by omega
    let U := Finset.Ioc M₁ K
    have hU_card : U.card = M₂ := by simp [U, Nat.card_Ioc, M₂]
    let S1_all := (Finset.Icc 0 M₁).powerset.filter (fun S₁ ↦ 0 ∈ S₁)
    have hsplit : w K = (2 : ℝ) ^ (-(K : ℝ) / 2) *
        ∑ S₁ ∈ S1_all, ∑ S₂ ∈ U.powerset,
          (2 : ℝ) ^ (-((((((S₁ ∪ S₂) + (S₁ ∪ S₂)).filter (· ≤ K)).card : ℝ)))) := by
      unfold w
      congr 1
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun S _ ↦ (S ∩ Finset.Icc 0 M₁, S ∩ U)) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
           Finset.mem_inter.mpr ⟨hS.2, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩⟩,
          Finset.mem_powerset.mpr Finset.inter_subset_right⟩
      · intro A hA B hB hEq
        simp only [Finset.mem_filter, Finset.mem_powerset] at hA hB
        simp only [Prod.mk.injEq] at hEq
        ext z
        by_cases hz : z ≤ M₁
        · have hz1 : z ∈ Finset.Icc 0 M₁ := Finset.mem_Icc.mpr ⟨Nat.zero_le _, hz⟩
          simpa [Finset.mem_inter, hz1] using Finset.ext_iff.mp hEq.1 z
        · by_cases hzK : z ≤ K
          · have hz2 : z ∈ U := Finset.mem_Ioc.mpr ⟨by omega, hzK⟩
            simpa [Finset.mem_inter, hz2] using Finset.ext_iff.mp hEq.2 z
          · have hAnot : z ∉ A := fun h ↦ hzK (Finset.mem_Icc.mp (hA.1 h)).2
            have hBnot : z ∉ B := fun h ↦ hzK (Finset.mem_Icc.mp (hB.1 h)).2
            simp [hAnot, hBnot]
      · rintro ⟨S₁, S₂⟩ hS12
        simp only [Finset.mem_product, S1_all, Finset.mem_filter, Finset.mem_powerset] at hS12
        refine ⟨S₁ ∪ S₂, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
          Finset.mem_union_left _ hS12.1.2⟩, ?_⟩
        · refine Finset.union_subset ?_ ?_
          · intro z hz; have := Finset.mem_Icc.mp (hS12.1.1 hz); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro z hz; have := Finset.mem_Ioc.mp (hS12.2 hz); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · ext z
          · simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_Icc]
            constructor
            · rintro ⟨h1 | h2, _, hle⟩
              · exact h1
              · have := Finset.mem_Ioc.mp (hS12.2 h2); omega
            · intro h1; have := Finset.mem_Icc.mp (hS12.1.1 h1); exact ⟨Or.inl h1, this⟩
          · simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨h1 | h2, hU⟩
              · have := Finset.mem_Icc.mp (hS12.1.1 h1); have := Finset.mem_Ioc.mp hU; omega
              · exact h2
            · intro h2; exact ⟨Or.inr h2, hS12.2 h2⟩
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS
        have hSunion : S ∩ Finset.Icc 0 M₁ ∪ S ∩ U = S := by
          ext z
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_Icc, U, Finset.mem_Ioc]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; have hzK := (Finset.mem_Icc.mp (hS.1 h)).2
            by_cases hle : z ≤ M₁
            · left; exact ⟨h, Nat.zero_le _, hle⟩
            · right; exact ⟨h, by omega, hzK⟩
        rw [hSunion]
    let P_of : Finset ℕ → Finset ℕ := fun S₁ ↦ (S₁ + S₁) ∩ Finset.Icc 0 M₁
    let Q_of : Finset ℕ → Finset ℕ := fun S₁ ↦ (S₁ + S₁) ∩ U
    have hPQ_add : ∀ S₁ ∈ S1_all, (P_of S₁).card + (Q_of S₁).card = (S₁ + S₁).card := by
      intro S₁ hS₁
      have hS₁sub : S₁ ⊆ Finset.Icc 0 M₁ := (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1)
      have hdisj : Disjoint (P_of S₁) (Q_of S₁) := by
        rw [Finset.disjoint_left]
        intro z h1 h2
        have a1 := Finset.mem_Icc.mp (Finset.mem_inter.mp h1).2
        have a2 := Finset.mem_Ioc.mp (Finset.mem_inter.mp h2).2
        omega
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext z
      simp only [P_of, Q_of, Finset.mem_union, Finset.mem_inter, Finset.mem_Icc, U, Finset.mem_Ioc]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases Finset.mem_add.mp h with ⟨u, hu, v, hv, rfl⟩
        have hu1 := (Finset.mem_Icc.mp (hS₁sub hu)).2
        have hv1 := (Finset.mem_Icc.mp (hS₁sub hv)).2
        by_cases hle : u + v ≤ M₁
        · left; exact ⟨h, Nat.zero_le _, hle⟩
        · right; exact ⟨h, by omega, by omega⟩
    have hP_ge : ∀ S₁ ∈ S1_all, S₁.card ≤ (P_of S₁).card := by
      intro S₁ hS₁
      have hS₁sub : S₁ ⊆ Finset.Icc 0 M₁ := (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1)
      have h0 : 0 ∈ S₁ := (Finset.mem_filter.mp hS₁).2
      refine Finset.card_le_card fun z hz ↦ Finset.mem_inter.mpr ⟨?_, hS₁sub hz⟩
      simpa using Finset.add_mem_add h0 hz
    have hPQ_ge : ∀ S₁ ∈ S1_all, 2 * S₁.card - 1 ≤ (P_of S₁).card + (Q_of S₁).card := by
      intro S₁ hS₁
      rw [hPQ_add S₁ hS₁]
      exact two_mul_card_sub_one_le_card_add_self ⟨0, (Finset.mem_filter.mp hS₁).2⟩
    have hinner_base : ∀ S₁ ∈ S1_all,
        ∑ S₂ ∈ U.powerset,
          (2 : ℝ) ^ (-((((((S₁ ∪ S₂) + (S₁ ∪ S₂)).filter (· ≤ K)).card : ℝ)))) ≤
        (2 : ℝ) ^ (-((P_of S₁).card : ℝ)) * ((2 : ℝ) / 3) ^ (Q_of S₁).card *
          ((3 : ℝ) / 2) ^ M₂ := by
      intro S₁ hS₁
      have h0 : 0 ∈ S₁ := (Finset.mem_filter.mp hS₁).2
      have hQU : Q_of S₁ ⊆ U := Finset.inter_subset_right
      have hle_sum : ∑ S₂ ∈ U.powerset,
            (2 : ℝ) ^ (-((((((S₁ ∪ S₂) + (S₁ ∪ S₂)).filter (· ≤ K)).card : ℝ)))) ≤
          (2 : ℝ) ^ (-(((P_of S₁).card + (Q_of S₁).card : ℕ) : ℝ)) *
            ∑ S₂ ∈ U.powerset, (2 : ℝ) ^ (-(((S₂ \ Q_of S₁).card : ℝ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun S₂ hS₂ ↦ ?_
        rw [Finset.mem_powerset] at hS₂
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        rw [← neg_add, neg_le_neg_iff]
        norm_cast
        have hdisj1 : Disjoint (P_of S₁) (Q_of S₁) := by
          rw [Finset.disjoint_left]; intro z h1 h2
          have := Finset.mem_Icc.mp (Finset.mem_inter.mp h1).2
          have := Finset.mem_Ioc.mp (Finset.mem_inter.mp h2).2; omega
        have hdisj2 : Disjoint (P_of S₁ ∪ Q_of S₁) (S₂ \ Q_of S₁) := by
          rw [Finset.disjoint_left]; intro z h1 h2
          rcases Finset.mem_sdiff.mp h2 with ⟨hzS₂, hznotQ⟩
          rcases Finset.mem_union.mp h1 with hP | hQ
          · have := Finset.mem_Icc.mp (Finset.mem_inter.mp hP).2
            have := Finset.mem_Ioc.mp (hS₂ hzS₂); omega
          · exact hznotQ hQ
        rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2]
        refine Finset.card_le_card fun z hz ↦ ?_
        rw [Finset.mem_filter]
        rcases Finset.mem_union.mp hz with hPQ | hS2
        · rcases Finset.mem_union.mp hPQ with hP | hQ
          · rcases Finset.mem_inter.mp hP with ⟨hzSS, hzI⟩
            refine ⟨Finset.add_subset_add Finset.subset_union_left Finset.subset_union_left hzSS, ?_⟩
            have := (Finset.mem_Icc.mp hzI).2; omega
          · rcases Finset.mem_inter.mp hQ with ⟨hzSS, hzU⟩
            refine ⟨Finset.add_subset_add Finset.subset_union_left Finset.subset_union_left hzSS,
              (Finset.mem_Ioc.mp hzU).2⟩
        · rcases Finset.mem_sdiff.mp hS2 with ⟨hzS₂, _⟩
          refine ⟨?_, (Finset.mem_Ioc.mp (hS₂ hzS₂)).2⟩
          simpa using Finset.add_mem_add (Finset.mem_union_left S₂ h0) (Finset.mem_union_right S₁ hzS₂)
      refine hle_sum.trans_eq ?_
      rw [sum_powerset_sdiff_weight U (Q_of S₁) hQU, hU_card]
      have hQle : (Q_of S₁).card ≤ M₂ := hU_card ▸ Finset.card_le_card hQU
      push_cast
      rw [neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_natCast, Real.rpow_natCast]
      have hsplit3 : ((3 : ℝ) / 2) ^ (M₂ - (Q_of S₁).card) * ((3 : ℝ) / 2) ^ (Q_of S₁).card =
          ((3 : ℝ) / 2) ^ M₂ := by
        rw [← pow_add, Nat.sub_add_cancel hQle]
      have hcomb : ((2 : ℝ) ^ (Q_of S₁).card)⁻¹ * (2 : ℝ) ^ (Q_of S₁).card = 1 :=
        inv_mul_cancel₀ (by positivity)
      have hinv3 : ((3 : ℝ) / 2) ^ (Q_of S₁).card * ((2 : ℝ) / 3) ^ (Q_of S₁).card = 1 := by
        rw [← mul_pow]; norm_num
      have h23 : ((3 : ℝ) / 2) ^ (M₂ - (Q_of S₁).card) =
          ((2 : ℝ) / 3) ^ (Q_of S₁).card * ((3 : ℝ) / 2) ^ M₂ := by
        calc ((3 : ℝ) / 2) ^ (M₂ - (Q_of S₁).card)
            = ((3 : ℝ) / 2) ^ (M₂ - (Q_of S₁).card) *
                (((3 : ℝ) / 2) ^ (Q_of S₁).card * ((2 : ℝ) / 3) ^ (Q_of S₁).card) := by
                rw [hinv3, mul_one]
          _ = (((3 : ℝ) / 2) ^ (M₂ - (Q_of S₁).card) * ((3 : ℝ) / 2) ^ (Q_of S₁).card) *
                ((2 : ℝ) / 3) ^ (Q_of S₁).card := by ring
          _ = ((2 : ℝ) / 3) ^ (Q_of S₁).card * ((3 : ℝ) / 2) ^ M₂ := by rw [hsplit3]; ring
      rw [h23]
      calc ((2 : ℝ) ^ (P_of S₁).card)⁻¹ * ((2 : ℝ) ^ (Q_of S₁).card)⁻¹ *
            ((2 : ℝ) ^ (Q_of S₁).card * (((2 : ℝ) / 3) ^ (Q_of S₁).card * ((3 : ℝ) / 2) ^ M₂))
          = ((2 : ℝ) ^ (P_of S₁).card)⁻¹ *
              (((2 : ℝ) ^ (Q_of S₁).card)⁻¹ * (2 : ℝ) ^ (Q_of S₁).card) *
              (((2 : ℝ) / 3) ^ (Q_of S₁).card * ((3 : ℝ) / 2) ^ M₂) := by ring
        _ = ((2 : ℝ) ^ (P_of S₁).card)⁻¹ * ((2 : ℝ) / 3) ^ (Q_of S₁).card *
              ((3 : ℝ) / 2) ^ M₂ := by rw [hcomb, mul_one]; ring
    have hPQ_weight : ∀ S₁ ∈ S1_all,
        (2 : ℝ) ^ (-((P_of S₁).card : ℝ)) * ((2 : ℝ) / 3) ^ (Q_of S₁).card ≤
          ((3 : ℝ) / 2) * ((1 : ℝ) / 3) ^ S₁.card := by
      intro S₁ hS₁
      have hP1 : S₁.card ≤ (P_of S₁).card := hP_ge S₁ hS₁
      have hPQ1 : 2 * S₁.card - 1 ≤ (P_of S₁).card + (Q_of S₁).card := hPQ_ge S₁ hS₁
      have hS1pos : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨0, (Finset.mem_filter.mp hS₁).2⟩
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]
      set p := (P_of S₁).card
      set q := (Q_of S₁).card
      set s := S₁.card
      have hp_eq : ((2 : ℝ)⁻¹) ^ p = ((2 : ℝ)⁻¹) ^ s * ((2 : ℝ)⁻¹) ^ (p - s) := by
        rw [← pow_add, Nat.add_sub_of_le hP1]
      rw [hp_eq]
      have hstep1 : ((2 : ℝ)⁻¹) ^ (p - s) ≤ ((2 : ℝ) / 3) ^ (p - s) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have hstep2 : ((2 : ℝ) / 3) ^ (p - s + q) ≤ ((2 : ℝ) / 3) ^ (s - 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      calc ((2 : ℝ)⁻¹) ^ s * ((2 : ℝ)⁻¹) ^ (p - s) * ((2 : ℝ) / 3) ^ q
          ≤ ((2 : ℝ)⁻¹) ^ s * ((2 : ℝ) / 3) ^ (p - s) * ((2 : ℝ) / 3) ^ q := by
            gcongr
        _ = ((2 : ℝ)⁻¹) ^ s * ((2 : ℝ) / 3) ^ (p - s + q) := by rw [mul_assoc, ← pow_add]
        _ ≤ ((2 : ℝ)⁻¹) ^ s * ((2 : ℝ) / 3) ^ (s - 1) := by gcongr
        _ = ((3 : ℝ) / 2) * ((1 : ℝ) / 3) ^ s := by
            have hs1 : s = (s - 1) + 1 := by omega
            set k := s - 1
            rw [hs1, pow_succ, pow_succ]
            calc ((2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹) * ((2 : ℝ) / 3) ^ k
                = (2 : ℝ)⁻¹ * (((2 : ℝ)⁻¹ * ((2 : ℝ) / 3)) ^ k) := by rw [mul_pow]; ring
              _ = ((3 : ℝ) / 2) * (((1 : ℝ) / 3) ^ k * ((1 : ℝ) / 3)) := by norm_num; ring
    have hinner_refined : ∀ S₁ ∈ S1_all, ∀ a ∈ S₁, 1 ≤ a → 2 * a ≤ M₂ →
        ∑ S₂ ∈ U.powerset,
          (2 : ℝ) ^ (-((((((S₁ ∪ S₂) + (S₁ ∪ S₂)).filter (· ≤ K)).card : ℝ)))) ≤
        ((8 : ℝ) / 9) ^ (M₂ / 3 - (Q_of S₁).card) *
          ((2 : ℝ) ^ (-((P_of S₁).card : ℝ)) * ((2 : ℝ) / 3) ^ (Q_of S₁).card *
            ((3 : ℝ) / 2) ^ M₂) := by
      intro S₁ hS₁ a haS ha1 ha2
      have h0 : 0 ∈ S₁ := (Finset.mem_filter.mp hS₁).2
      have hQU : Q_of S₁ ⊆ U := Finset.inter_subset_right
      obtain ⟨L0, hL0_card, hL0_sub, hL0_disj⟩ := exists_disjoint_step_pairs M₁ K a ha1 ha2
      let L := L0.filter (fun x ↦ x + a ∉ Q_of S₁)
      have hL_card : M₂ / 3 - (Q_of S₁).card ≤ L.card := by
        have hbad : (L0.filter (fun x ↦ x + a ∈ Q_of S₁)).card ≤ (Q_of S₁).card := by
          have : (L0.filter (fun x ↦ x + a ∈ Q_of S₁)).image (· + a) ⊆ Q_of S₁ := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
            exact (Finset.mem_filter.mp hx).2
          rw [← Finset.card_image_of_injective (L0.filter (fun x ↦ x + a ∈ Q_of S₁))
            (f := (· + a)) (fun _ _ h ↦ by dsimp only at h; omega)]
          exact Finset.card_le_card this
        have hpart := Finset.card_filter_add_card_filter_not (s := L0)
          (fun x ↦ x + a ∈ Q_of S₁)
        dsimp only [L]
        omega
      have hle_sum : ∑ S₂ ∈ U.powerset,
            (2 : ℝ) ^ (-((((((S₁ ∪ S₂) + (S₁ ∪ S₂)).filter (· ≤ K)).card : ℝ)))) ≤
          (2 : ℝ) ^ (-(((P_of S₁).card + (Q_of S₁).card : ℕ) : ℝ)) *
            ∑ S₂ ∈ U.powerset,
              (2 : ℝ) ^ (-(((((S₂ ∪ S₂.image (· + a)) ∩ U) \ Q_of S₁).card : ℝ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun S₂ hS₂ ↦ ?_
        rw [Finset.mem_powerset] at hS₂
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        rw [← neg_add, neg_le_neg_iff]
        norm_cast
        have hdisj1 : Disjoint (P_of S₁) (Q_of S₁) := by
          rw [Finset.disjoint_left]; intro z h1 h2
          have := Finset.mem_Icc.mp (Finset.mem_inter.mp h1).2
          have := Finset.mem_Ioc.mp (Finset.mem_inter.mp h2).2; omega
        have hdisj2 : Disjoint (P_of S₁ ∪ Q_of S₁) (((S₂ ∪ S₂.image (· + a)) ∩ U) \ Q_of S₁) := by
          rw [Finset.disjoint_left]; intro z h1 h2
          rcases Finset.mem_sdiff.mp h2 with ⟨hzU, hznotQ⟩
          rcases Finset.mem_union.mp h1 with hP | hQ
          · have := Finset.mem_Icc.mp (Finset.mem_inter.mp hP).2
            have := Finset.mem_Ioc.mp (Finset.mem_inter.mp hzU).2; omega
          · exact hznotQ hQ
        rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2]
        refine Finset.card_le_card fun z hz ↦ ?_
        rw [Finset.mem_filter]
        rcases Finset.mem_union.mp hz with hPQ | hrest
        · rcases Finset.mem_union.mp hPQ with hP | hQ
          · rcases Finset.mem_inter.mp hP with ⟨hzSS, hzI⟩
            refine ⟨Finset.add_subset_add Finset.subset_union_left Finset.subset_union_left hzSS, ?_⟩
            have := (Finset.mem_Icc.mp hzI).2; omega
          · rcases Finset.mem_inter.mp hQ with ⟨hzSS, hzU⟩
            refine ⟨Finset.add_subset_add Finset.subset_union_left Finset.subset_union_left hzSS,
              (Finset.mem_Ioc.mp hzU).2⟩
        · rcases Finset.mem_sdiff.mp hrest with ⟨hz1, _⟩
          rcases Finset.mem_inter.mp hz1 with ⟨hzS, hzU⟩
          refine ⟨?_, (Finset.mem_Ioc.mp hzU).2⟩
          rcases Finset.mem_union.mp hzS with hzS₂ | hzIm
          · simpa using Finset.add_mem_add (Finset.mem_union_left S₂ h0) (Finset.mem_union_right S₁ hzS₂)
          · rcases Finset.mem_image.mp hzIm with ⟨u, hu, rfl⟩
            simpa [add_comm] using Finset.add_mem_add (Finset.mem_union_left S₂ haS)
              (Finset.mem_union_right S₁ hu)
      have hpair_bd := sum_powerset_with_step_pairs U (Q_of S₁) hQU a (by omega) L
        (fun x hx ↦ hL0_sub x (Finset.mem_filter.mp hx).1)
        (fun x hx ↦ (Finset.mem_filter.mp hx).2)
        (fun x hx y hy hne ↦ hL0_disj x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne)
      have h89_mono : ((8 : ℝ) / 9) ^ L.card ≤ ((8 : ℝ) / 9) ^ (M₂ / 3 - (Q_of S₁).card) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hL_card
      have hQle : (Q_of S₁).card ≤ M₂ := hU_card ▸ Finset.card_le_card hQU
      have hEq_base : (2 : ℝ) ^ (-(((P_of S₁).card + (Q_of S₁).card : ℕ) : ℝ)) *
            ((2 : ℝ) ^ (Q_of S₁).card * ((3 : ℝ) / 2) ^ (U.card - (Q_of S₁).card)) =
          (2 : ℝ) ^ (-((P_of S₁).card : ℝ)) * ((2 : ℝ) / 3) ^ (Q_of S₁).card *
            ((3 : ℝ) / 2) ^ M₂ := by
        rw [hU_card]
        push_cast
        rw [neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_natCast, Real.rpow_natCast]
        have hsplit3 : ((3 : ℝ) / 2) ^ (M₂ - (Q_of S₁).card) * ((3 : ℝ) / 2) ^ (Q_of S₁).card =
            ((3 : ℝ) / 2) ^ M₂ := by
          rw [← pow_add, Nat.sub_add_cancel hQle]
        have hcomb : ((2 : ℝ) ^ (Q_of S₁).card)⁻¹ * (2 : ℝ) ^ (Q_of S₁).card = 1 :=
          inv_mul_cancel₀ (by positivity)
        have hinv3 : ((3 : ℝ) / 2) ^ (Q_of S₁).card * ((2 : ℝ) / 3) ^ (Q_of S₁).card = 1 := by
          rw [← mul_pow]; norm_num
        have h23 : ((3 : ℝ) / 2) ^ (M₂ - (Q_of S₁).card) =
            ((2 : ℝ) / 3) ^ (Q_of S₁).card * ((3 : ℝ) / 2) ^ M₂ := by
          calc ((3 : ℝ) / 2) ^ (M₂ - (Q_of S₁).card)
              = ((3 : ℝ) / 2) ^ (M₂ - (Q_of S₁).card) *
                  (((3 : ℝ) / 2) ^ (Q_of S₁).card * ((2 : ℝ) / 3) ^ (Q_of S₁).card) := by
                  rw [hinv3, mul_one]
            _ = (((3 : ℝ) / 2) ^ (M₂ - (Q_of S₁).card) * ((3 : ℝ) / 2) ^ (Q_of S₁).card) *
                  ((2 : ℝ) / 3) ^ (Q_of S₁).card := by ring
            _ = ((2 : ℝ) / 3) ^ (Q_of S₁).card * ((3 : ℝ) / 2) ^ M₂ := by rw [hsplit3]; ring
        rw [h23]
        calc ((2 : ℝ) ^ (P_of S₁).card)⁻¹ * ((2 : ℝ) ^ (Q_of S₁).card)⁻¹ *
              ((2 : ℝ) ^ (Q_of S₁).card * (((2 : ℝ) / 3) ^ (Q_of S₁).card * ((3 : ℝ) / 2) ^ M₂))
            = ((2 : ℝ) ^ (P_of S₁).card)⁻¹ *
                (((2 : ℝ) ^ (Q_of S₁).card)⁻¹ * (2 : ℝ) ^ (Q_of S₁).card) *
                (((2 : ℝ) / 3) ^ (Q_of S₁).card * ((3 : ℝ) / 2) ^ M₂) := by ring
          _ = ((2 : ℝ) ^ (P_of S₁).card)⁻¹ * ((2 : ℝ) / 3) ^ (Q_of S₁).card *
                ((3 : ℝ) / 2) ^ M₂ := by rw [hcomb, mul_one]; ring
      calc ∑ S₂ ∈ U.powerset,
            (2 : ℝ) ^ (-((((((S₁ ∪ S₂) + (S₁ ∪ S₂)).filter (· ≤ K)).card : ℝ))))
          ≤ (2 : ℝ) ^ (-(((P_of S₁).card + (Q_of S₁).card : ℕ) : ℝ)) *
              (((8 : ℝ) / 9) ^ L.card * ((2 : ℝ) ^ (Q_of S₁).card * ((3 : ℝ) / 2) ^ (U.card - (Q_of S₁).card))) :=
            hle_sum.trans (mul_le_mul_of_nonneg_left hpair_bd (by positivity))
        _ = ((8 : ℝ) / 9) ^ L.card *
              ((2 : ℝ) ^ (-(((P_of S₁).card + (Q_of S₁).card : ℕ) : ℝ)) *
               ((2 : ℝ) ^ (Q_of S₁).card * ((3 : ℝ) / 2) ^ (U.card - (Q_of S₁).card))) := by ring
        _ = ((8 : ℝ) / 9) ^ L.card *
              ((2 : ℝ) ^ (-((P_of S₁).card : ℝ)) * ((2 : ℝ) / 3) ^ (Q_of S₁).card *
               ((3 : ℝ) / 2) ^ M₂) := by rw [hEq_base]
        _ ≤ ((8 : ℝ) / 9) ^ (M₂ / 3 - (Q_of S₁).card) *
              ((2 : ℝ) ^ (-((P_of S₁).card : ℝ)) * ((2 : ℝ) / 3) ^ (Q_of S₁).card *
               ((3 : ℝ) / 2) ^ M₂) := by gcongr
    let Piece1 := S1_all.filter (fun S₁ ↦ ∀ a ∈ S₁, a = 0 ∨ M₁ / 2 < a)
    let Piece2 := S1_all.filter (fun S₁ ↦ 3 * M₁ ≤ 10 * (S₁.card - 1))
    let Piece3 := S1_all.filter (fun S₁ ↦ 10 * (S₁.card - 1) < 3 * M₁ ∧ 31 * M₁ ≤ 100 * (Q_of S₁).card)
    let Piece4 := S1_all.filter (fun S₁ ↦ (∃ a ∈ S₁, 1 ≤ a ∧ a ≤ M₁ / 2) ∧
      10 * (S₁.card - 1) < 3 * M₁ ∧ 100 * (Q_of S₁).card < 31 * M₁)
    have hcover : S1_all ⊆ Piece1 ∪ Piece2 ∪ Piece3 ∪ Piece4 := by
      intro S₁ hS₁
      simp only [Piece1, Piece2, Piece3, Piece4, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : ∀ a ∈ S₁, a = 0 ∨ M₁ / 2 < a
      · left; left; left; exact ⟨hS₁, h1⟩
      · push Not at h1
        rcases h1 with ⟨a, haS, ha0, hale⟩
        by_cases h2 : 3 * M₁ ≤ 10 * (S₁.card - 1)
        · left; left; right; exact ⟨hS₁, h2⟩
        · by_cases h3 : 31 * M₁ ≤ 100 * (Q_of S₁).card
          · left; right; exact ⟨hS₁, by omega, h3⟩
          · right; exact ⟨hS₁, ⟨a, haS, by omega, hale⟩, by omega, by omega⟩
    let inner : Finset ℕ → ℝ := fun S₁ ↦
      ∑ S₂ ∈ U.powerset,
        (2 : ℝ) ^ (-((((((S₁ ∪ S₂) + (S₁ ∪ S₂)).filter (· ≤ K)).card : ℝ))))
    have hinner_nonneg : ∀ S₁, 0 ≤ inner S₁ := fun S₁ ↦
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hsum_split : ∑ S₁ ∈ S1_all, inner S₁ ≤
        ∑ S₁ ∈ Piece1, inner S₁ + ∑ S₁ ∈ Piece2, inner S₁ +
        ∑ S₁ ∈ Piece3, inner S₁ + ∑ S₁ ∈ Piece4, inner S₁ := by
      have hsu : ∀ A B : Finset (Finset ℕ),
          ∑ S₁ ∈ A ∪ B, inner S₁ ≤ ∑ S₁ ∈ A, inner S₁ + ∑ S₁ ∈ B, inner S₁ := fun A B ↦ by
        have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := inner)
        have h2 : 0 ≤ ∑ S₁ ∈ A ∩ B, inner S₁ := Finset.sum_nonneg fun _ _ ↦ hinner_nonneg _
        linarith
      calc ∑ S₁ ∈ S1_all, inner S₁
          ≤ ∑ S₁ ∈ Piece1 ∪ Piece2 ∪ Piece3 ∪ Piece4, inner S₁ :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ ↦ hinner_nonneg _)
        _ ≤ ∑ S₁ ∈ Piece1 ∪ Piece2 ∪ Piece3, inner S₁ + ∑ S₁ ∈ Piece4, inner S₁ := hsu _ _
        _ ≤ (∑ S₁ ∈ Piece1 ∪ Piece2, inner S₁ + ∑ S₁ ∈ Piece3, inner S₁) +
              ∑ S₁ ∈ Piece4, inner S₁ := by gcongr; exact hsu _ _
        _ ≤ ((∑ S₁ ∈ Piece1, inner S₁ + ∑ S₁ ∈ Piece2, inner S₁) + ∑ S₁ ∈ Piece3, inner S₁) +
              ∑ S₁ ∈ Piece4, inner S₁ := by gcongr; exact hsu _ _
        _ = _ := by ring
    have hsum_all_S1 : ∀ T : Finset ℕ, 0 ∉ T →
        ∑ R ∈ T.powerset, ((1 : ℝ) / 3) ^ R.card = ((4 : ℝ) / 3) ^ T.card := by
      intro T _
      rw [Finset.sum_powerset_apply_card (f := fun k ↦ ((1 : ℝ) / 3) ^ k)]
      have hbin := add_pow ((1 : ℝ) / 3) 1 T.card
      have h43 : (1 : ℝ) / 3 + 1 = 4 / 3 := by norm_num
      rw [h43] at hbin
      rw [hbin]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [mul_comm]
    have hS1_sum_eq : ∑ S₁ ∈ S1_all, ((1 : ℝ) / 3) ^ S₁.card =
        ((1 : ℝ) / 3) * ((4 : ℝ) / 3) ^ M₁ := by
      have hbij : ∑ S₁ ∈ S1_all, ((1 : ℝ) / 3) ^ S₁.card =
          ∑ R ∈ (Finset.Icc 1 M₁).powerset, ((1 : ℝ) / 3) * ((1 : ℝ) / 3) ^ R.card := by
        refine Finset.sum_bij (fun S₁ _ ↦ S₁.erase 0) ?_ ?_ ?_ ?_
        · intro S₁ hS₁
          simp only [S1_all, Finset.mem_filter, Finset.mem_powerset] at hS₁
          rw [Finset.mem_powerset]
          intro z hz
          have h1 := Finset.mem_Icc.mp (hS₁.1 (Finset.mem_of_mem_erase hz))
          have h2 := Finset.ne_of_mem_erase hz
          exact Finset.mem_Icc.mpr ⟨by omega, h1.2⟩
        · intro A hA B hB hEq
          have h0A := (Finset.mem_filter.mp hA).2
          have h0B := (Finset.mem_filter.mp hB).2
          rw [← Finset.insert_erase h0A, ← Finset.insert_erase h0B, hEq]
        · intro R hR
          rw [Finset.mem_powerset] at hR
          have h0R : 0 ∉ R := fun h ↦ by have := (Finset.mem_Icc.mp (hR h)).1; omega
          refine ⟨insert 0 R, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
            Finset.mem_insert_self 0 R⟩, Finset.erase_insert h0R⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzR
          · exact Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩
          · have := Finset.mem_Icc.mp (hR hzR); exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
        · intro S₁ hS₁
          have h0 := (Finset.mem_filter.mp hS₁).2
          have hc : S₁.card = (S₁.erase 0).card + 1 := by
            rw [Finset.card_erase_of_mem h0]; have := Finset.card_pos.mpr ⟨0, h0⟩; omega
          rw [hc, pow_succ']
      rw [hbij, ← Finset.mul_sum, hsum_all_S1 (Finset.Icc 1 M₁) (by simp), Nat.card_Icc]
      simp
    have hbase_prod : (2 : ℝ) ^ (-(K : ℝ) / 2) * (((4 : ℝ) / 3) ^ M₁ * ((3 : ℝ) / 2) ^ M₂) ≤ 2 := by
      have hM : ((4 : ℝ) / 3) ^ M₁ * ((3 : ℝ) / 2) ^ M₁ = (2 : ℝ) ^ M₁ := by
        rw [← mul_pow]; norm_num
      have hM2_split : ((3 : ℝ) / 2) ^ M₂ ≤ ((3 : ℝ) / 2) * ((3 : ℝ) / 2) ^ M₁ := by
        rcases eq_or_lt_of_le hM₂_ge with hEq | hlt
        · rw [← hEq]; linarith [show (0 : ℝ) ≤ ((3 : ℝ) / 2) ^ M₁ by positivity]
        · have : M₂ = M₁ + 1 := by omega
          rw [this, pow_succ']
      have h2pow : (2 : ℝ) ^ (-(K : ℝ) / 2) * (2 : ℝ) ^ M₁ ≤ 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
        have : (2 : ℝ) * (M₁ : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 2 * M₁ ≤ K by omega)
        linarith
      calc (2 : ℝ) ^ (-(K : ℝ) / 2) * (((4 : ℝ) / 3) ^ M₁ * ((3 : ℝ) / 2) ^ M₂)
          ≤ (2 : ℝ) ^ (-(K : ℝ) / 2) * (((4 : ℝ) / 3) ^ M₁ * (((3 : ℝ) / 2) * ((3 : ℝ) / 2) ^ M₁)) := by
            gcongr
        _ = ((3 : ℝ) / 2) * ((2 : ℝ) ^ (-(K : ℝ) / 2) * (((4 : ℝ) / 3) ^ M₁ * ((3 : ℝ) / 2) ^ M₁)) := by ring
        _ = ((3 : ℝ) / 2) * ((2 : ℝ) ^ (-(K : ℝ) / 2) * (2 : ℝ) ^ M₁) := by rw [hM]
        _ ≤ ((3 : ℝ) / 2) * 1 := by gcongr
        _ ≤ 2 := by norm_num
    have hPiece1 : (2 : ℝ) ^ (-(K : ℝ) / 2) * ∑ S₁ ∈ Piece1, inner S₁ ≤ 2 * ρ ^ K := by
      have hsum1 : ∑ S₁ ∈ Piece1, inner S₁ ≤
          (((3 : ℝ) / 2) * ((3 : ℝ) / 2) ^ M₂) * ∑ S₁ ∈ Piece1, ((1 : ℝ) / 3) ^ S₁.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun S₁ hS₁ ↦ ?_
        have hS₁' : S₁ ∈ S1_all := (Finset.mem_filter.mp hS₁).1
        calc inner S₁
            ≤ (2 : ℝ) ^ (-((P_of S₁).card : ℝ)) * ((2 : ℝ) / 3) ^ (Q_of S₁).card *
                ((3 : ℝ) / 2) ^ M₂ := hinner_base S₁ hS₁'
          _ ≤ (((3 : ℝ) / 2) * ((1 : ℝ) / 3) ^ S₁.card) * ((3 : ℝ) / 2) ^ M₂ :=
              mul_le_mul_of_nonneg_right (hPQ_weight S₁ hS₁') (by positivity)
          _ = ((3 : ℝ) / 2) * ((3 : ℝ) / 2) ^ M₂ * ((1 : ℝ) / 3) ^ S₁.card := by ring
      have hcard1 : ∑ S₁ ∈ Piece1, ((1 : ℝ) / 3) ^ S₁.card ≤
          ((1 : ℝ) / 3) * ((4 : ℝ) / 3) ^ (M₁ - M₁ / 2) := by
        have hinj : ∑ S₁ ∈ Piece1, ((1 : ℝ) / 3) ^ S₁.card ≤
            ∑ R ∈ (Finset.Ioc (M₁ / 2) M₁).powerset, ((1 : ℝ) / 3) * ((1 : ℝ) / 3) ^ R.card := by
          let img := Piece1.image (fun S₁ ↦ S₁.erase 0)
          have himg_sub : img ⊆ (Finset.Ioc (M₁ / 2) M₁).powerset := by
            intro R hR
            rcases Finset.mem_image.mp hR with ⟨S₁, hS₁, rfl⟩
            rcases Finset.mem_filter.mp hS₁ with ⟨hS₁a, hall⟩
            have hS₁sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁a).1
            rw [Finset.mem_powerset]
            intro z hz
            have hzS := Finset.mem_of_mem_erase hz
            have hzne := Finset.ne_of_mem_erase hz
            have hgt : M₁ / 2 < z := (hall z hzS).resolve_left hzne
            exact Finset.mem_Ioc.mpr ⟨hgt, (Finset.mem_Icc.mp (hS₁sub hzS)).2⟩
          have heq_img : ∑ S₁ ∈ Piece1, ((1 : ℝ) / 3) ^ S₁.card =
              ∑ R ∈ img, ((1 : ℝ) / 3) * ((1 : ℝ) / 3) ^ R.card := by
            refine Finset.sum_bij (fun S₁ _ ↦ S₁.erase 0)
              (fun S₁ hS₁ ↦ Finset.mem_image_of_mem _ hS₁) ?_ ?_ ?_
            · intro A hA B hB hEq
              have h0A := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
              have h0B := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
              rw [← Finset.insert_erase h0A, ← Finset.insert_erase h0B, hEq]
            · intro R hR
              rcases Finset.mem_image.mp hR with ⟨S₁, hS₁, rfl⟩
              exact ⟨S₁, hS₁, rfl⟩
            · intro S₁ hS₁
              have h0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hS₁).1).2
              have hc : S₁.card = (S₁.erase 0).card + 1 := by
                rw [Finset.card_erase_of_mem h0]; have := Finset.card_pos.mpr ⟨0, h0⟩; omega
              rw [hc, pow_succ']
          rw [heq_img]
          exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ ↦ by positivity)
        refine hinj.trans_eq ?_
        rw [← Finset.mul_sum, hsum_all_S1 (Finset.Ioc (M₁ / 2) M₁) (by simp), Nat.card_Ioc]
      have hdecay1 : ((3 : ℝ) / 4) ^ (M₁ / 2) ≤ ρ ^ K := by
        have hK4 : K ≤ 5 * (M₁ / 2) := by omega
        calc ((3 : ℝ) / 4) ^ (M₁ / 2)
            ≤ (ρ ^ 5) ^ (M₁ / 2) := pow_le_pow_left₀ (by norm_num) (by norm_num [ρ]) _
          _ = ρ ^ (5 * (M₁ / 2)) := by rw [← pow_mul]
          _ ≤ ρ ^ K := pow_le_pow_of_le_one hρ_pos.le hρ_lt.le hK4
      have hsplit43 : ((4 : ℝ) / 3) ^ (M₁ - M₁ / 2) =
          ((3 : ℝ) / 4) ^ (M₁ / 2) * ((4 : ℝ) / 3) ^ M₁ := by
        have h1 : ((4 : ℝ) / 3) ^ (M₁ - M₁ / 2) * ((4 : ℝ) / 3) ^ (M₁ / 2) = ((4 : ℝ) / 3) ^ M₁ := by
          rw [← pow_add, Nat.sub_add_cancel (Nat.div_le_self M₁ 2)]
        have h2 : ((4 : ℝ) / 3) ^ (M₁ / 2) * ((3 : ℝ) / 4) ^ (M₁ / 2) = 1 := by
          rw [← mul_pow]; norm_num
        calc ((4 : ℝ) / 3) ^ (M₁ - M₁ / 2)
            = ((4 : ℝ) / 3) ^ (M₁ - M₁ / 2) *
                (((4 : ℝ) / 3) ^ (M₁ / 2) * ((3 : ℝ) / 4) ^ (M₁ / 2)) := by rw [h2, mul_one]
          _ = (((4 : ℝ) / 3) ^ (M₁ - M₁ / 2) * ((4 : ℝ) / 3) ^ (M₁ / 2)) *
                ((3 : ℝ) / 4) ^ (M₁ / 2) := by ring
          _ = ((3 : ℝ) / 4) ^ (M₁ / 2) * ((4 : ℝ) / 3) ^ M₁ := by rw [h1]; ring
      calc (2 : ℝ) ^ (-(K : ℝ) / 2) * ∑ S₁ ∈ Piece1, inner S₁
          ≤ (2 : ℝ) ^ (-(K : ℝ) / 2) *
              (((3 : ℝ) / 2) * ((3 : ℝ) / 2) ^ M₂ *
               (((1 : ℝ) / 3) * ((4 : ℝ) / 3) ^ (M₁ - M₁ / 2))) := by
            gcongr; exact hsum1.trans (mul_le_mul_of_nonneg_left hcard1 (by positivity))
        _ = ((1 : ℝ) / 2) * ((3 : ℝ) / 4) ^ (M₁ / 2) *
              ((2 : ℝ) ^ (-(K : ℝ) / 2) * (((4 : ℝ) / 3) ^ M₁ * ((3 : ℝ) / 2) ^ M₂)) := by
            rw [hsplit43]; ring
        _ ≤ ((1 : ℝ) / 2) * ρ ^ K * 2 := by gcongr
        _ ≤ 2 * ρ ^ K := by linarith [pow_pos hρ_pos K]
    have hPiece2 : (2 : ℝ) ^ (-(K : ℝ) / 2) * ∑ S₁ ∈ Piece2, inner S₁ ≤ 2 * ρ ^ K := by
      have hsum2 : ∑ S₁ ∈ Piece2, inner S₁ ≤
          (((3 : ℝ) / 2) * ((3 : ℝ) / 2) ^ M₂) * ∑ S₁ ∈ Piece2, ((1 : ℝ) / 3) ^ S₁.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun S₁ hS₁ ↦ ?_
        have hS₁' : S₁ ∈ S1_all := (Finset.mem_filter.mp hS₁).1
        calc inner S₁
            ≤ (2 : ℝ) ^ (-((P_of S₁).card : ℝ)) * ((2 : ℝ) / 3) ^ (Q_of S₁).card *
                ((3 : ℝ) / 2) ^ M₂ := hinner_base S₁ hS₁'
          _ ≤ (((3 : ℝ) / 2) * ((1 : ℝ) / 3) ^ S₁.card) * ((3 : ℝ) / 2) ^ M₂ :=
              mul_le_mul_of_nonneg_right (hPQ_weight S₁ hS₁') (by positivity)
          _ = ((3 : ℝ) / 2) * ((3 : ℝ) / 2) ^ M₂ * ((1 : ℝ) / 3) ^ S₁.card := by ring
      have htilt : ∑ S₁ ∈ Piece2, ((1 : ℝ) / 3) ^ S₁.card ≤
          ((1 : ℝ) / 3) * (((7 : ℝ) / 9) ^ (3 * M₁ / 10) * ((10 : ℝ) / 7) ^ M₁) := by
        have hstep : ∑ S₁ ∈ Piece2, ((1 : ℝ) / 3) ^ S₁.card ≤
            ((7 : ℝ) / 9) ^ (3 * M₁ / 10) *
              ∑ S₁ ∈ Piece2, ((1 : ℝ) / 3) * ((3 : ℝ) / 7) ^ (S₁.card - 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun S₁ hS₁ ↦ ?_
          rcases Finset.mem_filter.mp hS₁ with ⟨hS₁a, hge⟩
          have h0 := (Finset.mem_filter.mp hS₁a).2
          have hspos : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨0, h0⟩
          have hr : 3 * M₁ / 10 ≤ S₁.card - 1 := by omega
          have hpow1 : ((1 : ℝ) / 3) ^ S₁.card =
              ((1 : ℝ) / 3) * ((1 : ℝ) / 3) ^ (S₁.card - 1) := by
            conv_lhs => rw [show S₁.card = (S₁.card - 1) + 1 by omega, pow_succ']
          rw [hpow1]
          have h97 : (1 : ℝ) ≤ ((7 : ℝ) / 9) ^ (3 * M₁ / 10) * ((9 : ℝ) / 7) ^ (S₁.card - 1) := by
            have h1 : ((9 : ℝ) / 7) ^ (3 * M₁ / 10) ≤ ((9 : ℝ) / 7) ^ (S₁.card - 1) :=
              pow_le_pow_right₀ (by norm_num) hr
            calc (1 : ℝ) = ((7 : ℝ) / 9) ^ (3 * M₁ / 10) * ((9 : ℝ) / 7) ^ (3 * M₁ / 10) := by
                  rw [← mul_pow]; norm_num
              _ ≤ ((7 : ℝ) / 9) ^ (3 * M₁ / 10) * ((9 : ℝ) / 7) ^ (S₁.card - 1) := by gcongr
          calc ((1 : ℝ) / 3) * ((1 : ℝ) / 3) ^ (S₁.card - 1)
              = 1 * (((1 : ℝ) / 3) * ((1 : ℝ) / 3) ^ (S₁.card - 1)) := by ring
            _ ≤ (((7 : ℝ) / 9) ^ (3 * M₁ / 10) * ((9 : ℝ) / 7) ^ (S₁.card - 1)) *
                  (((1 : ℝ) / 3) * ((1 : ℝ) / 3) ^ (S₁.card - 1)) := by gcongr
            _ = ((7 : ℝ) / 9) ^ (3 * M₁ / 10) *
                  (((1 : ℝ) / 3) * (((9 : ℝ) / 7) * ((1 : ℝ) / 3)) ^ (S₁.card - 1)) := by
                  rw [mul_pow]; ring
            _ = ((7 : ℝ) / 9) ^ (3 * M₁ / 10) *
                  (((1 : ℝ) / 3) * ((3 : ℝ) / 7) ^ (S₁.card - 1)) := by norm_num
        have hsum_tilt : ∑ S₁ ∈ Piece2, ((1 : ℝ) / 3) * ((3 : ℝ) / 7) ^ (S₁.card - 1) ≤
            ((1 : ℝ) / 3) * ((10 : ℝ) / 7) ^ M₁ := by
          calc ∑ S₁ ∈ Piece2, ((1 : ℝ) / 3) * ((3 : ℝ) / 7) ^ (S₁.card - 1)
              ≤ ∑ S₁ ∈ S1_all, ((1 : ℝ) / 3) * ((3 : ℝ) / 7) ^ (S₁.card - 1) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ ↦ by positivity)
            _ = ((1 : ℝ) / 3) * ∑ R ∈ (Finset.Icc 1 M₁).powerset, ((3 : ℝ) / 7) ^ R.card := by
                rw [← Finset.mul_sum]; congr 1
                refine Finset.sum_bij (fun S₁ _ ↦ S₁.erase 0) ?_ ?_ ?_ ?_
                · intro S₁ hS₁
                  simp only [S1_all, Finset.mem_filter, Finset.mem_powerset] at hS₁
                  rw [Finset.mem_powerset]; intro z hz
                  have h1 := Finset.mem_Icc.mp (hS₁.1 (Finset.mem_of_mem_erase hz))
                  have h2 := Finset.ne_of_mem_erase hz
                  exact Finset.mem_Icc.mpr ⟨by omega, h1.2⟩
                · intro A hA B hB hEq
                  rw [← Finset.insert_erase (Finset.mem_filter.mp hA).2,
                    ← Finset.insert_erase (Finset.mem_filter.mp hB).2, hEq]
                · intro R hR
                  rw [Finset.mem_powerset] at hR
                  have h0R : 0 ∉ R := fun h ↦ by have := (Finset.mem_Icc.mp (hR h)).1; omega
                  refine ⟨insert 0 R, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
                    Finset.mem_insert_self 0 R⟩, Finset.erase_insert h0R⟩
                  intro z hz
                  rcases Finset.mem_insert.mp hz with rfl | hzR
                  · exact Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩
                  · have := Finset.mem_Icc.mp (hR hzR); exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
                · intro S₁ hS₁
                  rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hS₁).2]
            _ = ((1 : ℝ) / 3) * ((10 : ℝ) / 7) ^ M₁ := by
                congr 1
                rw [Finset.sum_powerset_apply_card (f := fun k ↦ ((3 : ℝ) / 7) ^ k), Nat.card_Icc]
                simp only [add_tsub_cancel_right]
                have := add_pow ((3 : ℝ) / 7) 1 M₁
                simpa [mul_comm, show (3 : ℝ) / 7 + 1 = 10 / 7 by norm_num] using this.symm
        calc ∑ S₁ ∈ Piece2, ((1 : ℝ) / 3) ^ S₁.card
            ≤ ((7 : ℝ) / 9) ^ (3 * M₁ / 10) * (((1 : ℝ) / 3) * ((10 : ℝ) / 7) ^ M₁) :=
              hstep.trans (mul_le_mul_of_nonneg_left hsum_tilt (by positivity))
          _ = ((1 : ℝ) / 3) * (((7 : ℝ) / 9) ^ (3 * M₁ / 10) * ((10 : ℝ) / 7) ^ M₁) := by ring
      set q10 := M₁ / 10
      have hq10_ge : 10 ≤ q10 := by omega
      have hratio2 : ((7 : ℝ) / 9) ^ (3 * M₁ / 10) * ((10 : ℝ) / 7) ^ M₁ ≤
          2 * ρ ^ K * ((4 : ℝ) / 3) ^ M₁ := by
        have h1 : ((7 : ℝ) / 9) ^ (3 * M₁ / 10) ≤ ((7 : ℝ) / 9) ^ (3 * q10) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have h2 : ((10 : ℝ) / 7) ^ M₁ / ((4 : ℝ) / 3) ^ M₁ =
            ((15 : ℝ) / 14) ^ M₁ := by
          rw [← div_pow]; norm_num
        have h3 : ((15 : ℝ) / 14) ^ M₁ ≤ ((15 : ℝ) / 14) ^ 9 * ((15 : ℝ) / 14) ^ (10 * q10) := by
          have : M₁ ≤ 9 + 10 * q10 := by omega
          calc ((15 : ℝ) / 14) ^ M₁ ≤ ((15 : ℝ) / 14) ^ (9 + 10 * q10) :=
                pow_le_pow_right₀ (by norm_num) this
            _ = ((15 : ℝ) / 14) ^ 9 * ((15 : ℝ) / 14) ^ (10 * q10) := pow_add _ _ _
        have h15_9 : ((15 : ℝ) / 14) ^ 9 ≤ 2 := by norm_num
        have hcore : ((7 : ℝ) / 9) ^ 3 * ((15 : ℝ) / 14) ^ 10 ≤ ρ ^ 25 := by
          norm_num [ρ]
        have hK25 : K ≤ 25 * q10 := by omega
        have hpow_core : ((7 : ℝ) / 9) ^ (3 * q10) * ((15 : ℝ) / 14) ^ (10 * q10) ≤ ρ ^ K := by
          calc ((7 : ℝ) / 9) ^ (3 * q10) * ((15 : ℝ) / 14) ^ (10 * q10)
              = (((7 : ℝ) / 9) ^ 3 * ((15 : ℝ) / 14) ^ 10) ^ q10 := by
                rw [mul_pow, ← pow_mul, ← pow_mul]
            _ ≤ (ρ ^ 25) ^ q10 := pow_le_pow_left₀ (by positivity) hcore q10
            _ = ρ ^ (25 * q10) := by rw [← pow_mul]
            _ ≤ ρ ^ K := pow_le_pow_of_le_one hρ_pos.le hρ_lt.le hK25
        rw [← div_le_iff₀ (by positivity : (0 : ℝ) < ((4 : ℝ) / 3) ^ M₁), mul_div_assoc, h2]
        calc ((7 : ℝ) / 9) ^ (3 * M₁ / 10) * ((15 : ℝ) / 14) ^ M₁
            ≤ ((7 : ℝ) / 9) ^ (3 * q10) * (((15 : ℝ) / 14) ^ 9 * ((15 : ℝ) / 14) ^ (10 * q10)) := by
              gcongr
          _ = ((15 : ℝ) / 14) ^ 9 * (((7 : ℝ) / 9) ^ (3 * q10) * ((15 : ℝ) / 14) ^ (10 * q10)) := by ring
          _ ≤ 2 * ρ ^ K := by gcongr
      calc (2 : ℝ) ^ (-(K : ℝ) / 2) * ∑ S₁ ∈ Piece2, inner S₁
          ≤ (2 : ℝ) ^ (-(K : ℝ) / 2) *
              (((3 : ℝ) / 2) * ((3 : ℝ) / 2) ^ M₂ *
               (((1 : ℝ) / 3) * (((7 : ℝ) / 9) ^ (3 * M₁ / 10) * ((10 : ℝ) / 7) ^ M₁))) := by
            gcongr; exact hsum2.trans (mul_le_mul_of_nonneg_left htilt (by positivity))
        _ ≤ (2 : ℝ) ^ (-(K : ℝ) / 2) *
              (((3 : ℝ) / 2) * ((3 : ℝ) / 2) ^ M₂ *
               (((1 : ℝ) / 3) * (2 * ρ ^ K * ((4 : ℝ) / 3) ^ M₁))) := by gcongr
        _ = ρ ^ K * ((2 : ℝ) ^ (-(K : ℝ) / 2) * (((4 : ℝ) / 3) ^ M₁ * ((3 : ℝ) / 2) ^ M₂)) := by ring
        _ ≤ ρ ^ K * 2 := by gcongr
        _ = 2 * ρ ^ K := by ring
    have hPiece3 : (2 : ℝ) ^ (-(K : ℝ) / 2) * ∑ S₁ ∈ Piece3, inner S₁ ≤ 2 * ρ ^ K := by
      have hgap : ∀ S₁ ∈ Piece3,
          (2 : ℝ) ^ (-((P_of S₁).card : ℝ)) * ((2 : ℝ) / 3) ^ (Q_of S₁).card ≤
            ((2 : ℝ) / 3) ^ (M₁ / 100) * (((3 : ℝ) / 2) * ((1 : ℝ) / 3) ^ S₁.card) := by
        intro S₁ hS₁
        rcases Finset.mem_filter.mp hS₁ with ⟨hS₁a, hlt, hQge⟩
        have hP1 : S₁.card ≤ (P_of S₁).card := hP_ge S₁ hS₁a
        have hS1pos : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨0, (Finset.mem_filter.mp hS₁a).2⟩
        have hQ_excess : (S₁.card - 1) + M₁ / 100 ≤ (Q_of S₁).card := by omega
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow]
        have h1 : ((2 : ℝ)⁻¹) ^ (P_of S₁).card ≤ ((2 : ℝ)⁻¹) ^ S₁.card :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hP1
        have h2 : ((2 : ℝ) / 3) ^ (Q_of S₁).card ≤
            ((2 : ℝ) / 3) ^ (M₁ / 100) * ((2 : ℝ) / 3) ^ (S₁.card - 1) := by
          rw [← pow_add, add_comm]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hQ_excess
        calc ((2 : ℝ)⁻¹) ^ (P_of S₁).card * ((2 : ℝ) / 3) ^ (Q_of S₁).card
            ≤ ((2 : ℝ)⁻¹) ^ S₁.card * (((2 : ℝ) / 3) ^ (M₁ / 100) * ((2 : ℝ) / 3) ^ (S₁.card - 1)) := by
              gcongr
          _ = ((2 : ℝ) / 3) ^ (M₁ / 100) * (((2 : ℝ)⁻¹) ^ S₁.card * ((2 : ℝ) / 3) ^ (S₁.card - 1)) := by ring
          _ = ((2 : ℝ) / 3) ^ (M₁ / 100) * (((3 : ℝ) / 2) * ((1 : ℝ) / 3) ^ S₁.card) := by
              congr 1
              have hs1 : S₁.card = (S₁.card - 1) + 1 := by omega
              set k := S₁.card - 1
              rw [hs1, pow_succ, pow_succ]
              calc ((2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹) * ((2 : ℝ) / 3) ^ k
                  = (2 : ℝ)⁻¹ * (((2 : ℝ)⁻¹ * ((2 : ℝ) / 3)) ^ k) := by rw [mul_pow]; ring
                _ = ((3 : ℝ) / 2) * (((1 : ℝ) / 3) ^ k * ((1 : ℝ) / 3)) := by norm_num; ring
      have hdecay3 : ((2 : ℝ) / 3) ^ (M₁ / 100) ≤ ρ ^ K := by
        have hK300 : K ≤ 300 * (M₁ / 100) := by omega
        have hbase3 : ((2 : ℝ) / 3) ≤ ρ ^ 300 := by
          have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 : ℝ) / 1000 by norm_num) 300
          have heq : (1 : ℝ) + -(1 : ℝ) / 1000 = ρ := by norm_num [ρ]
          rw [heq] at hbern
          have h710 : (7 : ℝ) / 10 ≤ ρ ^ 300 := by
            have h1 : (1 : ℝ) + ((300 : ℕ) : ℝ) * (-(1 : ℝ) / 1000) = 7 / 10 := by norm_num
            rw [h1] at hbern
            exact hbern
          exact le_trans (by norm_num) h710
        calc ((2 : ℝ) / 3) ^ (M₁ / 100)
            ≤ (ρ ^ 300) ^ (M₁ / 100) := pow_le_pow_left₀ (by norm_num) hbase3 _
          _ = ρ ^ (300 * (M₁ / 100)) := by rw [← pow_mul]
          _ ≤ ρ ^ K := pow_le_pow_of_le_one hρ_pos.le hρ_lt.le hK300
      have hsum3 : ∑ S₁ ∈ Piece3, inner S₁ ≤
          ((2 : ℝ) / 3) ^ (M₁ / 100) * (((3 : ℝ) / 2) * ((3 : ℝ) / 2) ^ M₂) *
            ∑ S₁ ∈ S1_all, ((1 : ℝ) / 3) ^ S₁.card := by
        calc ∑ S₁ ∈ Piece3, inner S₁
            ≤ ∑ S₁ ∈ Piece3, ((2 : ℝ) / 3) ^ (M₁ / 100) * (((3 : ℝ) / 2) * ((3 : ℝ) / 2) ^ M₂) *
                ((1 : ℝ) / 3) ^ S₁.card := by
              refine Finset.sum_le_sum fun S₁ hS₁ ↦ ?_
              have hS₁a := (Finset.mem_filter.mp hS₁).1
              calc inner S₁
                  ≤ (2 : ℝ) ^ (-((P_of S₁).card : ℝ)) * ((2 : ℝ) / 3) ^ (Q_of S₁).card *
                      ((3 : ℝ) / 2) ^ M₂ := hinner_base S₁ hS₁a
                _ ≤ (((2 : ℝ) / 3) ^ (M₁ / 100) * (((3 : ℝ) / 2) * ((1 : ℝ) / 3) ^ S₁.card)) *
                      ((3 : ℝ) / 2) ^ M₂ :=
                    mul_le_mul_of_nonneg_right (hgap S₁ hS₁) (by positivity)
                _ = _ := by ring
          _ = ((2 : ℝ) / 3) ^ (M₁ / 100) * (((3 : ℝ) / 2) * ((3 : ℝ) / 2) ^ M₂) *
                ∑ S₁ ∈ Piece3, ((1 : ℝ) / 3) ^ S₁.card := by rw [Finset.mul_sum]
          _ ≤ ((2 : ℝ) / 3) ^ (M₁ / 100) * (((3 : ℝ) / 2) * ((3 : ℝ) / 2) ^ M₂) *
                ∑ S₁ ∈ S1_all, ((1 : ℝ) / 3) ^ S₁.card :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ ↦ by positivity)) (by positivity)
      calc (2 : ℝ) ^ (-(K : ℝ) / 2) * ∑ S₁ ∈ Piece3, inner S₁
          ≤ (2 : ℝ) ^ (-(K : ℝ) / 2) *
              (((2 : ℝ) / 3) ^ (M₁ / 100) * (((3 : ℝ) / 2) * ((3 : ℝ) / 2) ^ M₂) *
               (((1 : ℝ) / 3) * ((4 : ℝ) / 3) ^ M₁)) := by
            rw [← hS1_sum_eq]; gcongr
        _ = ((1 : ℝ) / 2) * ((2 : ℝ) / 3) ^ (M₁ / 100) *
              ((2 : ℝ) ^ (-(K : ℝ) / 2) * (((4 : ℝ) / 3) ^ M₁ * ((3 : ℝ) / 2) ^ M₂)) := by ring
        _ ≤ ((1 : ℝ) / 2) * ρ ^ K * 2 := by gcongr
        _ ≤ 2 * ρ ^ K := by linarith [pow_pos hρ_pos K]
    have hPiece4 : (2 : ℝ) ^ (-(K : ℝ) / 2) * ∑ S₁ ∈ Piece4, inner S₁ ≤ 2 * ρ ^ K := by
      have hdecay4 : ((8 : ℝ) / 9) ^ (M₁ / 50) ≤ ρ ^ K := by
        have hK110 : K ≤ 110 * (M₁ / 50) := by omega
        have hbase4 : ((8 : ℝ) / 9) ≤ ρ ^ 110 := by
          have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 : ℝ) / 1000 by norm_num) 110
          have heq : (1 : ℝ) + -(1 : ℝ) / 1000 = ρ := by norm_num [ρ]
          rw [heq] at hbern
          have h89 : (89 : ℝ) / 100 ≤ ρ ^ 110 := by
            have h1 : (1 : ℝ) + ((110 : ℕ) : ℝ) * (-(1 : ℝ) / 1000) = 89 / 100 := by norm_num
            rw [h1] at hbern
            exact hbern
          exact le_trans (by norm_num) h89
        calc ((8 : ℝ) / 9) ^ (M₁ / 50)
            ≤ (ρ ^ 110) ^ (M₁ / 50) := pow_le_pow_left₀ (by norm_num) hbase4 _
          _ = ρ ^ (110 * (M₁ / 50)) := by rw [← pow_mul]
          _ ≤ ρ ^ K := pow_le_pow_of_le_one hρ_pos.le hρ_lt.le hK110
      have hsum4 : ∑ S₁ ∈ Piece4, inner S₁ ≤
          ((8 : ℝ) / 9) ^ (M₁ / 50) * (((3 : ℝ) / 2) * ((3 : ℝ) / 2) ^ M₂) *
            ∑ S₁ ∈ S1_all, ((1 : ℝ) / 3) ^ S₁.card := by
        calc ∑ S₁ ∈ Piece4, inner S₁
            ≤ ∑ S₁ ∈ Piece4, ((8 : ℝ) / 9) ^ (M₁ / 50) * (((3 : ℝ) / 2) * ((3 : ℝ) / 2) ^ M₂) *
                ((1 : ℝ) / 3) ^ S₁.card := by
              refine Finset.sum_le_sum fun S₁ hS₁ ↦ ?_
              rcases Finset.mem_filter.mp hS₁ with ⟨hS₁a, ⟨a, haS, ha1, hale⟩, _, hQlt⟩
              have ha2 : 2 * a ≤ M₂ := by omega
              have hdiff : M₁ / 50 ≤ M₂ / 3 - (Q_of S₁).card := by omega
              calc inner S₁
                  ≤ ((8 : ℝ) / 9) ^ (M₂ / 3 - (Q_of S₁).card) *
                      ((2 : ℝ) ^ (-((P_of S₁).card : ℝ)) * ((2 : ℝ) / 3) ^ (Q_of S₁).card *
                       ((3 : ℝ) / 2) ^ M₂) := hinner_refined S₁ hS₁a a haS ha1 ha2
                _ ≤ ((8 : ℝ) / 9) ^ (M₁ / 50) *
                      ((((3 : ℝ) / 2) * ((1 : ℝ) / 3) ^ S₁.card) * ((3 : ℝ) / 2) ^ M₂) :=
                    mul_le_mul
                      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hdiff)
                      (mul_le_mul_of_nonneg_right (hPQ_weight S₁ hS₁a) (by positivity))
                      (by positivity) (by positivity)
                _ = _ := by ring
          _ = ((8 : ℝ) / 9) ^ (M₁ / 50) * (((3 : ℝ) / 2) * ((3 : ℝ) / 2) ^ M₂) *
                ∑ S₁ ∈ Piece4, ((1 : ℝ) / 3) ^ S₁.card := by rw [Finset.mul_sum]
          _ ≤ ((8 : ℝ) / 9) ^ (M₁ / 50) * (((3 : ℝ) / 2) * ((3 : ℝ) / 2) ^ M₂) *
                ∑ S₁ ∈ S1_all, ((1 : ℝ) / 3) ^ S₁.card :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ ↦ by positivity)) (by positivity)
      calc (2 : ℝ) ^ (-(K : ℝ) / 2) * ∑ S₁ ∈ Piece4, inner S₁
          ≤ (2 : ℝ) ^ (-(K : ℝ) / 2) *
              (((8 : ℝ) / 9) ^ (M₁ / 50) * (((3 : ℝ) / 2) * ((3 : ℝ) / 2) ^ M₂) *
               (((1 : ℝ) / 3) * ((4 : ℝ) / 3) ^ M₁)) := by
            rw [← hS1_sum_eq]; gcongr
        _ = ((1 : ℝ) / 2) * ((8 : ℝ) / 9) ^ (M₁ / 50) *
              ((2 : ℝ) ^ (-(K : ℝ) / 2) * (((4 : ℝ) / 3) ^ M₁ * ((3 : ℝ) / 2) ^ M₂)) := by ring
        _ ≤ ((1 : ℝ) / 2) * ρ ^ K * 2 := by gcongr
        _ ≤ 2 * ρ ^ K := by linarith [pow_pos hρ_pos K]
    rw [hsplit]
    calc (2 : ℝ) ^ (-(K : ℝ) / 2) * ∑ S₁ ∈ S1_all, inner S₁
        ≤ (2 : ℝ) ^ (-(K : ℝ) / 2) *
            (∑ S₁ ∈ Piece1, inner S₁ + ∑ S₁ ∈ Piece2, inner S₁ +
             ∑ S₁ ∈ Piece3, inner S₁ + ∑ S₁ ∈ Piece4, inner S₁) :=
          mul_le_mul_of_nonneg_left hsum_split (by positivity)
      _ = (2 : ℝ) ^ (-(K : ℝ) / 2) * ∑ S₁ ∈ Piece1, inner S₁ +
          (2 : ℝ) ^ (-(K : ℝ) / 2) * ∑ S₁ ∈ Piece2, inner S₁ +
          (2 : ℝ) ^ (-(K : ℝ) / 2) * ∑ S₁ ∈ Piece3, inner S₁ +
          (2 : ℝ) ^ (-(K : ℝ) / 2) * ∑ S₁ ∈ Piece4, inner S₁ := by ring
      _ ≤ 2 * ρ ^ K + 2 * ρ ^ K + 2 * ρ ^ K + 2 * ρ ^ K := by linarith
      _ ≤ 10 * ρ ^ K := by linarith [pow_pos hρ_pos K]
  let C : ℝ := max 10 (∑ K ∈ Finset.range 1000, w K / ρ ^ K)
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ρ, hρ_pos, hρ_lt, fun K ↦ ?_⟩
  by_cases hK : 1000 ≤ K
  · exact (hlarge K hK).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hmem : K ∈ Finset.range 1000 := Finset.mem_range.mpr (by omega)
    have hle : w K / ρ ^ K ≤ ∑ j ∈ Finset.range 1000, w j / ρ ^ j :=
      Finset.single_le_sum (fun j _ ↦ div_nonneg (w_nonneg j) (by positivity)) hmem
    have hleC : w K / ρ ^ K ≤ C := hle.trans (le_max_right _ _)
    exact (div_le_iff₀ (pow_pos hρ_pos K)).mp hleC

lemma summable_w : Summable w := by
  obtain ⟨C, _, ρ, hρ0, hρ1, hbd⟩ := w_le_exp_decay
  exact Summable.of_nonneg_of_le w_nonneg hbd ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left C)

lemma summable_w_even : Summable (fun k ↦ w (2 * k)) :=
  summable_w.comp_injective (fun _ _ h ↦ by omega)

lemma summable_w_odd : Summable (fun k ↦ w (2 * k + 1)) :=
  summable_w.comp_injective (fun _ _ h ↦ by omega)

/-- Exact parity limit for `upperThirdSF (2 * q)`. -/
theorem upperThirdSF_tendsto_even :
    Tendsto (fun q : ℕ ↦ ((upperThirdSF (2 * q)).card : ℝ) / (2 : ℝ) ^ (q : ℝ))
      atTop (𝓝 (1 + ∑' k : ℕ, w (2 * k))) := by
  simp_rw [upperThirdSF_even_div]
  have h1 : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m, w (2 * k)) atTop
      (𝓝 (∑' k : ℕ, w (2 * k))) := summable_w_even.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun q : ℕ ↦ (q + 2) / 3) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b; refine ⟨3 * b, fun q hq ↦ by omega⟩
  exact (h1.comp h2).const_add 1

/-- Exact parity limit for `upperThirdSF (2 * q + 1)`. -/
theorem upperThirdSF_tendsto_odd :
    Tendsto (fun q : ℕ ↦ ((upperThirdSF (2 * q + 1)).card : ℝ) /
        (2 : ℝ) ^ (((2 * q + 1 : ℕ) : ℝ) / 2))
      atTop (𝓝 (Real.sqrt 2 + ∑' k : ℕ, w (2 * k + 1))) := by
  simp_rw [upperThirdSF_odd_div]
  have h1 : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m, w (2 * k + 1)) atTop
      (𝓝 (∑' k : ℕ, w (2 * k + 1))) := summable_w_odd.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun q : ℕ ↦ (q + 1) / 3) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b; refine ⟨3 * b, fun q hq ↦ by omega⟩
  exact (h1.comp h2).const_add (Real.sqrt 2)

/-- Uniform `O(2^(n/2))` upper bound for `upperThirdSF n`. -/
theorem upperThirdSF_card_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ((upperThirdSF n).card : ℝ) ≤ C * (2 : ℝ) ^ ((n : ℝ) / 2) := by
  let C : ℝ := Real.sqrt 2 + ∑' k : ℕ, w k
  have hCpos : 0 < C := by
    have h1 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h2 : 0 ≤ ∑' k : ℕ, w k := tsum_nonneg w_nonneg
    linarith
  refine ⟨C, hCpos, fun n ↦ ?_⟩
  rw [← div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 2))]
  rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
  · have hconv : (2 : ℝ) ^ (((2 * q : ℕ) : ℝ) / 2) = (2 : ℝ) ^ (q : ℝ) := by
      congr 1; push_cast; ring
    rw [hconv, upperThirdSF_even_div]
    have hsum_le : ∑ k ∈ Finset.range ((q + 2) / 3), w (2 * k) ≤ ∑' k : ℕ, w k := by
      calc ∑ k ∈ Finset.range ((q + 2) / 3), w (2 * k)
          = ∑ m ∈ (Finset.range ((q + 2) / 3)).image (2 * ·), w m := by
            rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
        _ ≤ ∑' k : ℕ, w k := summable_w.sum_le_tsum _ (fun k _ ↦ w_nonneg _)
    have h1le : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  · rw [upperThirdSF_odd_div]
    have hsum_le : ∑ k ∈ Finset.range ((q + 1) / 3), w (2 * k + 1) ≤ ∑' k : ℕ, w k := by
      calc ∑ k ∈ Finset.range ((q + 1) / 3), w (2 * k + 1)
          = ∑ m ∈ (Finset.range ((q + 1) / 3)).image (fun k ↦ 2 * k + 1), w m := by
            rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
        _ ≤ ∑' k : ℕ, w k := summable_w.sum_le_tsum _ (fun k _ ↦ w_nonneg _)
    linarith

end JSP000616
