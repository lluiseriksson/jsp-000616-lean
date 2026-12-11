import JSP000616.Defs
import JSP000616.UpperThird
import JSP000616.Structure
import JSP000616.FourierContainer

open Filter Real Finset
open scoped Topology

namespace JSP000616

/-! ### Section 5 of Green (2004): Exceptional sets, Cameron–Erdős Conjecture, and Erdős #748 -/

/-- Helper: for any `M₁ ≤ M₂`, if `1 ≤ x` and `3 * x ≤ N` and `49 * N ≤ 100 * (M₂ - M₁)`,
then there exist at least `N / 7` pairwise disjoint pairs `{y, y + x}` inside `Icc (M₁ + 1) M₂`. -/
lemma exists_step_pairs_in_Icc {N M₁ M₂ x : ℕ} (hN : 1000 ≤ N)
    (hx1 : 1 ≤ x) (hx3 : 3 * x ≤ N) (hlen : 49 * N ≤ 100 * (M₂ - M₁)) :
    ∃ P : Finset (ℕ × ℕ),
      N / 7 ≤ P.card ∧
      (∀ p ∈ P, p.1 ∈ Finset.Icc (M₁ + 1) M₂ ∧ p.2 ∈ Finset.Icc (M₁ + 1) M₂ ∧
        p.1 ≠ p.2 ∧ p.2 = p.1 + x) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ({p.1, p.2} : Finset ℕ) ∩ {q.1, q.2} = ∅) := by
  by_cases h2x : 2 * x ≤ M₂ - M₁
  · obtain ⟨L, hL_card, hL_sub, hL_disj⟩ := exists_disjoint_step_pairs M₁ M₂ x hx1 h2x
    refine ⟨L.image (fun y ↦ (y, y + x)), ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective L (fun _ _ h ↦ (Prod.mk.inj h).1)]
      omega
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨y, hyL, rfl⟩
      rcases hL_sub y hyL with ⟨h1, h2⟩
      rw [Finset.mem_Ioc] at h1 h2
      exact ⟨Finset.mem_Icc.mpr ⟨by omega, h1.2⟩,
        Finset.mem_Icc.mpr ⟨by omega, h2.2⟩, by omega, rfl⟩
    · intro p hp q hq hne
      rcases Finset.mem_image.mp hp with ⟨y₁, hy₁, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨y₂, hy₂, rfl⟩
      exact hL_disj y₁ hy₁ y₂ hy₂ (fun h ↦ hne (by subst h; rfl))
  · -- `M₂ - M₁ < 2 * x`: take `t := M₂ - M₁ - x` pairs `(M₁ + 1 + j, M₁ + 1 + j + x)` for `j < t`!
    set t := M₂ - M₁ - x
    refine ⟨(Finset.range t).image (fun j ↦ (M₁ + 1 + j, M₁ + 1 + j + x)), ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by have := (Prod.mk.inj h).1; omega),
        Finset.card_range]
      omega
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, rfl⟩
    · intro p hp q hq hne
      rcases Finset.mem_image.mp hp with ⟨j₁, hj₁, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨j₂, hj₂, rfl⟩
      rw [Finset.mem_range] at hj₁ hj₂
      have hnej : j₁ ≠ j₂ := fun h ↦ hne (by subst h; rfl)
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      rintro (rfl | rfl) (h | h) <;> omega

/-- Helper: for any even `e ∈ [2, N]`, there exist at least `N / 9` pairwise disjoint pairs
`{y₁, y₂} ⊆ oddInterval N` such that either `y₂ = y₁ + e` or `y₁ + y₂ = e`. -/
lemma exists_odd_forbidden_pairs {N e : ℕ} (hN : 1000 ≤ N)
    (he2 : 2 ≤ e) (heN : e ≤ N) (heven : e % 2 = 0) :
    ∃ P : Finset (ℕ × ℕ),
      N / 9 ≤ P.card ∧
      (∀ p ∈ P, p.1 ∈ oddInterval N ∧ p.2 ∈ oddInterval N ∧ p.1 ≠ p.2 ∧
        (p.2 = p.1 + e ∨ p.1 + p.2 = e)) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ({p.1, p.2} : Finset ℕ) ∩ {q.1, q.2} = ∅) := by
  by_cases hhalf : 2 * e ≤ N
  · -- `e ≤ N / 2`: map `oddInterval N` to `Ioc 0 ((N + 1) / 2)` via `k ↦ 2 * k - 1`, step `s = e / 2`!
    set s := e / 2
    set M := (N + 1) / 2
    have hs1 : 1 ≤ s := by omega
    have hs2 : 2 * s ≤ M - 0 := by omega
    obtain ⟨L, hL_card, hL_sub, hL_disj⟩ := exists_disjoint_step_pairs 0 M s hs1 hs2
    refine ⟨L.image (fun k ↦ (2 * k - 1, 2 * (k + s) - 1)), ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn]
      · omega
      · intro k₁ hk₁ k₂ hk₂ hEq
        have h1 := (Finset.mem_Ioc.mp (hL_sub k₁ hk₁).1).1
        have h2 := (Finset.mem_Ioc.mp (hL_sub k₂ hk₂).1).1
        have hfst := (Prod.mk.inj hEq).1
        omega
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨k, hkL, rfl⟩
      rcases hL_sub k hkL with ⟨h1, h2⟩
      rw [Finset.mem_Ioc] at h1 h2
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩,
        by omega, Or.inl (by omega)⟩
    · intro p hp q hq hne
      rcases Finset.mem_image.mp hp with ⟨k₁, hk₁, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨k₂, hk₂, rfl⟩
      have hnek : k₁ ≠ k₂ := fun h ↦ hne (by subst h; rfl)
      have hd := hL_disj k₁ hk₁ k₂ hk₂ hnek
      have h1 := (Finset.mem_Ioc.mp (hL_sub k₁ hk₁).1).1
      have h2 := (Finset.mem_Ioc.mp (hL_sub k₂ hk₂).1).1
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      rintro (rfl | rfl) (h | h)
      · exact hnek (by omega)
      · have hmem : k₁ ∈ ({k₁, k₁ + s} : Finset ℕ) ∩ {k₂, k₂ + s} :=
          Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _,
            Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by omega))⟩
        rw [hd] at hmem; exact Finset.notMem_empty _ hmem
      · have hmem : k₂ ∈ ({k₁, k₁ + s} : Finset ℕ) ∩ {k₂, k₂ + s} :=
          Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by omega)),
            Finset.mem_insert_self _ _⟩
        rw [hd] at hmem; exact Finset.notMem_empty _ hmem
      · exact hnek (by omega)
  · -- `N / 2 < e ≤ N`: take odd `y = 2 * j + 1 < e / 2` paired with `e - (2 * j + 1)`!
    set t := (e / 2) / 2
    refine ⟨(Finset.range t).image (fun j ↦ (2 * j + 1, e - (2 * j + 1))), ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by have := (Prod.mk.inj h).1; omega),
        Finset.card_range]
      omega
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩,
        by omega, Or.inr (by omega)⟩
    · intro p hp q hq hne
      rcases Finset.mem_image.mp hp with ⟨j₁, hj₁, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨j₂, hj₂, rfl⟩
      rw [Finset.mem_range] at hj₁ hj₂
      have hnej : j₁ ≠ j₂ := fun h ↦ hne (by subst h; rfl)
      ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      rintro (rfl | rfl) (h | h) <;> omega

/-- Bridge lemma: avoiding pairwise disjoint ordered pairs `P ⊆ U × U` gives at most
`3 ^ |P| * 2 ^ (|U| - 2 * |P|)` subsets of `U`. -/
lemma card_subsets_avoiding_prod_pairs (U : Finset ℕ) (P : Finset (ℕ × ℕ))
    (h1 : ∀ p ∈ P, p.1 ∈ U) (h2 : ∀ p ∈ P, p.2 ∈ U) (hne : ∀ p ∈ P, p.1 ≠ p.2)
    (hdisj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ({p.1, p.2} : Finset ℕ) ∩ {q.1, q.2} = ∅) :
    (U.powerset.filter (fun S ↦ ∀ p ∈ P, ¬ (p.1 ∈ S ∧ p.2 ∈ S))).card ≤
      3 ^ P.card * 2 ^ (U.card - 2 * P.card) := by
  let Q : Finset (Finset ℕ) := P.image (fun p ↦ ({p.1, p.2} : Finset ℕ))
  have hQ_card : Q.card = P.card := by
    refine Finset.card_image_of_injOn fun p hp q hq hEq ↦ ?_
    by_contra hne_pq
    have hd := hdisj p hp q hq hne_pq
    have hmem : p.1 ∈ ({p.1, p.2} : Finset ℕ) ∩ {q.1, q.2} :=
      Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hEq ▸ Finset.mem_insert_self _ _⟩
    rw [hd] at hmem; exact Finset.notMem_empty _ hmem
  have hQ_sub : ∀ e ∈ Q, e ⊆ U := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
    exact Finset.insert_subset_iff.mpr ⟨h1 p hp, Finset.singleton_subset_iff.mpr (h2 p hp)⟩
  have hQ_two : ∀ e ∈ Q, e.card = 2 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
    exact Finset.card_pair (hne p hp)
  have hQ_disj : (Q : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro e₁ he₁ e₂ he₂ hne_e
    rcases Finset.mem_image.mp he₁ with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨q, hq, rfl⟩
    have hne_pq : p ≠ q := fun h ↦ hne_e (by subst h; rfl)
    exact Finset.disjoint_iff_inter_eq_empty.mpr (hdisj p hp q hq hne_pq)
  have hfilt_eq : U.powerset.filter (fun S ↦ ∀ p ∈ P, ¬ (p.1 ∈ S ∧ p.2 ∈ S)) =
      U.powerset.filter (fun S ↦ ∀ e ∈ Q, ¬ e ⊆ S) := by
    ext S
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    constructor
    · intro hS e he hsub
      rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
      exact hS p hp ⟨hsub (Finset.mem_insert_self _ _),
        hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    · intro hS p hp ⟨hp1, hp2⟩
      exact hS {p.1, p.2} (Finset.mem_image_of_mem _ hp)
        (Finset.insert_subset_iff.mpr ⟨hp1, Finset.singleton_subset_iff.mpr hp2⟩)
  rw [hfilt_eq, card_subsets_avoiding_disjoint_pairs U Q hQ_sub hQ_two hQ_disj, hQ_card]

/-- Helper: `(3 / 4 : ℝ) ^ k ≤ 2 * (2 : ℝ) ^ (-(k : ℝ) / 3)`. -/
lemma three_fourths_pow_le_two_rpow (k : ℕ) :
    ((3 : ℝ) / 4) ^ k ≤ 2 * (2 : ℝ) ^ (-(k : ℝ) / 3) := by
  have hbase : ((3 : ℝ) / 4) ^ 3 ≤ (1 : ℝ) / 2 := by norm_num
  set q := k / 3
  have h1 : ((3 : ℝ) / 4) ^ k ≤ ((3 : ℝ) / 4) ^ (3 * q) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_div_le k 3)
  have h2 : ((3 : ℝ) / 4) ^ (3 * q) ≤ ((1 : ℝ) / 2) ^ q := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) hbase q
  have h3 : ((1 : ℝ) / 2) ^ q = (2 : ℝ) ^ (-(q : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  have h4 : (2 : ℝ) ^ (-(q : ℝ)) ≤ 2 * (2 : ℝ) ^ (-(k : ℝ) / 3) := by
    have hmul : 2 * (2 : ℝ) ^ (-(k : ℝ) / 3) = (2 : ℝ) ^ (1 - (k : ℝ) / 3) := by
      conv_lhs => arg 1; rw [show (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) by simp]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [hmul]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hk : (k : ℝ) ≤ 3 * (q : ℝ) + 2 := by exact_mod_cast (show k ≤ 3 * q + 2 by omega)
    linarith
  exact h1.trans (h2.trans (h3.symm ▸ h4))

/-- Corollary 13 of Green (2004): the number of sum-free subsets of `{1, ..., N}` that are
neither purely odd nor contained in `[(N + 1)/3, N]` is at most `2 ^ ((1/2 - c) * N)` for some `c > 0`. -/
theorem corollary13_exceptions :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ N : ℕ in atTop,
        (((sumFreeSets N \ ((oddInterval N).powerset ∪ upperThirdSF N)).card) : ℝ) ≤
          (2 : ℝ) ^ ((1 / 2 - c) * (N : ℝ)) := by
  set ε : ℝ := (1 : ℝ) / 10 ^ 32
  set γ : ℝ := (1 : ℝ) / 10000
  set η : ℝ := (1 : ℝ) / 1000
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ (1 : ℝ) / 10 ^ 20 := by dsimp only [ε]; norm_num
  have hγ0 : 0 < γ := by positivity
  have hδ : ε ^ ((1 : ℝ) / 8) = (1 : ℝ) / 10 ^ 4 := by
    dsimp only [ε]
    have hpow : ((1 : ℝ) / 10 ^ 4) ^ (8 : ℕ) = (1 : ℝ) / 10 ^ 32 := by norm_num
    rw [← hpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  -- Eventually `16 * N ≤ 2 ^ ((1 / 1000) * N)`
  have hev_lin : ∀ᶠ N : ℕ in atTop, 16 * (N : ℝ) ≤ (2 : ℝ) ^ ((1 / 1000 : ℝ) * (N : ℝ)) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set rate : ℝ := (1 / 1000 : ℝ) * Real.log 2
    have hrate : 0 < rate := by positivity
    refine Filter.eventually_atTop.mpr ⟨Nat.ceil (32 / rate ^ 2) + 1, fun N hN ↦ ?_⟩
    have hNge : 32 / rate ^ 2 < (N : ℝ) := by
      have : (Nat.ceil (32 / rate ^ 2) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN
      linarith [Nat.le_ceil (32 / rate ^ 2)]
    have hexp : (rate * (N : ℝ)) ^ 2 / 2 ≤ Real.exp (rate * (N : ℝ)) := by
      have hnn : 0 ≤ rate * (N : ℝ) := by positivity
      have h := Real.sum_le_exp_of_nonneg hnn 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have h2eq : (2 : ℝ) ^ ((1 / 1000 : ℝ) * (N : ℝ)) = Real.exp (rate * (N : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; dsimp only [rate]; ring
    rw [h2eq]
    have h16 : 16 * (N : ℝ) ≤ (rate * (N : ℝ)) ^ 2 / 2 := by
      have : 32 ≤ rate ^ 2 * (N : ℝ) := by rw [div_lt_iff₀ (by positivity)] at hNge; linarith
      nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
    exact h16.trans hexp
  refine ⟨(1 : ℝ) / 10000, by norm_num, ?_⟩
  filter_upwards [exists_container_family hε0 hγ0, hev_lin, Filter.eventually_ge_atTop 10000]
    with N hcont h16N hN10000
  obtain ⟨ℱ, hℱ_card, hℱ_prop, hℱ_cov⟩ := hcont
  let Except := sumFreeSets N \ ((oddInterval N).powerset ∪ upperThirdSF N)
  -- For every `F ∈ ℱ`, bound `|Except.filter (· ⊆ F)| ≤ 2 ^ ((1/2 - 1/5000) * N)`!
  have hF_bound : ∀ F ∈ ℱ, ((Except.filter (fun A ↦ A ⊆ F)).card : ℝ) ≤
      (2 : ℝ) ^ ((1 / 2 - 1 / 5000 : ℝ) * (N : ℝ)) := by
    intro F hF
    obtain ⟨hF_sub, hF_trip⟩ := hℱ_prop F hF
    let SF_F := Except.filter (fun A ↦ A ⊆ F)
    by_cases hsmall : (F.card : ℝ) < (1 / 2 - η) * (N : ℝ)
    · -- Case 0: `|F| < (1/2 - 1/1000) * N`, so `|SF_F| ≤ 2^|F| ≤ 2^((1/2 - 1/5000) * N)`
      have hsub : SF_F ⊆ F.powerset := fun A hA ↦
        Finset.mem_powerset.mpr (Finset.mem_filter.mp hA).2
      have hcard : (SF_F.card : ℝ) ≤ (2 : ℝ) ^ (F.card : ℝ) := by
        rw [Real.rpow_natCast]
        have : SF_F.card ≤ 2 ^ F.card := (Finset.card_le_card hsub).trans (by rw [Finset.card_powerset])
        exact_mod_cast this
      refine hcard.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      dsimp only [η] at hsmall; linarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
    · push Not at hsmall
      have hstruct := proposition7_structure (by omega : 1000 ≤ N) hF_sub hε0 hε1 (by dsimp only [η]; norm_num)
        hsmall hF_trip
      rw [hδ] at hstruct
      rcases hstruct with ⟨m, M, hmM, hMm_le, hFout_le⟩ | hFeven_le
      · -- Case 2: `F` is mostly contained in `I := Icc (m + 1) M`, and every `A ∈ SF_F` has `x ∈ A` with `3 * x ≤ N`!
        let I := Finset.Icc (m + 1) M
        let Fout := F \ I
        have hI_card : I.card = M - m := by rw [Nat.card_Icc]; omega
        have hlen_ge : 49 * N ≤ 100 * (M - m) := by
          have hsplit : F.card ≤ I.card + Fout.card := by
            have : F ⊆ I ∪ Fout := fun a ha ↦ by
              by_cases h : a ∈ I
              · exact Finset.mem_union_left _ h
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha, h⟩)
            exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)
          have h1 : (F.card : ℝ) ≤ ((M - m : ℕ) : ℝ) + (Fout.card : ℝ) := by
            rw [← hI_card]; exact_mod_cast hsplit
          have hNR : (10000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10000
          have h2 : (49 : ℝ) * (N : ℝ) ≤ 100 * ((M - m : ℕ) : ℝ) := by
            dsimp only [η] at hsmall; linarith
          exact_mod_cast h2
        -- Partition `SF_F` by `x ∈ Icc 1 (N / 3)` such that `x ∈ A`
        have hcover_x : SF_F ⊆ (Finset.Icc 1 (N / 3)).biUnion (fun x ↦ SF_F.filter (fun A ↦ x ∈ A)) := by
          intro A hA
          have hA_ex : A ∈ Except := (Finset.mem_filter.mp hA).1
          rcases Finset.mem_sdiff.mp hA_ex with ⟨hA_sf, hA_not⟩
          have hnot_up : A ∉ upperThirdSF N := fun h ↦ hA_not (Finset.mem_union_right _ h)
          have hex : ∃ x ∈ A, ¬ (N + 1 ≤ 3 * x) := by
            by_contra hall; push Not at hall
            exact hnot_up (Finset.mem_filter.mpr ⟨hA_sf, hall⟩)
          rcases hex with ⟨x, hxA, hx3⟩
          have hxI : x ∈ Finset.Icc 1 N := (Finset.mem_powerset.mp (Finset.mem_filter.mp hA_sf).1) hxA
          have hx1 := (Finset.mem_Icc.mp hxI).1
          exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_Icc.mpr ⟨hx1, by omega⟩,
            Finset.mem_filter.mpr ⟨hA, hxA⟩⟩
        have hper_x : ∀ x ∈ Finset.Icc 1 (N / 3),
            ((SF_F.filter (fun A ↦ x ∈ A)).card : ℝ) ≤
              2 * (2 : ℝ) ^ (-( (N / 7 : ℕ) : ℝ) / 3) * (2 : ℝ) ^ ((M - m : ℕ) : ℝ) *
                (2 : ℝ) ^ (Fout.card : ℝ) := by
          intro x hx
          have hx_bd := Finset.mem_Icc.mp hx
          obtain ⟨P, hP_card, hP_mem, hP_disj⟩ :=
            exists_step_pairs_in_Icc (by omega : 1000 ≤ N) hx_bd.1 (by omega) hlen_ge
          let goodI := I.powerset.filter (fun S ↦ ∀ p ∈ P, ¬ (p.1 ∈ S ∧ p.2 ∈ S))
          have hgoodI_card : goodI.card ≤ 3 ^ P.card * 2 ^ (I.card - 2 * P.card) :=
            card_subsets_avoiding_prod_pairs I P
              (fun p hp ↦ (hP_mem p hp).1) (fun p hp ↦ (hP_mem p hp).2.1)
              (fun p hp ↦ (hP_mem p hp).2.2.1) hP_disj
          -- Inject `A ∈ SF_F.filter (x ∈ ·)` into `goodI ×ˢ Fout.powerset` via `A ↦ (A ∩ I, A \ I)`!
          have hinj : (SF_F.filter (fun A ↦ x ∈ A)).card ≤ goodI.card * Fout.powerset.card := by
            rw [← Finset.card_product]
            have hsub : (SF_F.filter (fun A ↦ x ∈ A)).image (fun A ↦ (A ∩ I, A \ I)) ⊆
                goodI ×ˢ Fout.powerset := by
              intro q hq
              rcases Finset.mem_image.mp hq with ⟨A, hA, rfl⟩
              rcases Finset.mem_filter.mp hA with ⟨hA_SF, hxA⟩
              rcases Finset.mem_filter.mp hA_SF with ⟨hA_ex, hAF⟩
              have hA_sf : IsSumFreeFinset A := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hA_ex).1).2
              refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, fun p hp ⟨h1, h2⟩ ↦ ?_⟩,
                Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hAF subset_rfl)⟩
              have hp1 : p.1 ∈ A := (Finset.mem_inter.mp h1).1
              have hp2 : p.2 ∈ A := (Finset.mem_inter.mp h2).1
              have heq := (hP_mem p hp).2.2.2
              exact hA_sf p.1 hp1 x hxA (heq ▸ hp2)
            rw [← Finset.card_image_of_injective (SF_F.filter (fun A ↦ x ∈ A))
              (f := fun A ↦ (A ∩ I, A \ I)) (fun A₁ A₂ hEq ↦ by
                dsimp only at hEq; simp only [Prod.mk.injEq] at hEq
                ext z; by_cases hz : z ∈ I
                · simpa [Finset.mem_inter, hz] using Finset.ext_iff.mp hEq.1 z
                · simpa [Finset.mem_sdiff, hz] using Finset.ext_iff.mp hEq.2 z)]
            exact Finset.card_le_card hsub
          have h2P_le : 2 * P.card ≤ I.card := by
            have hU : P.biUnion (fun p ↦ ({p.1, p.2} : Finset ℕ)) ⊆ I :=
              Finset.biUnion_subset.mpr fun p hp ↦
                Finset.insert_subset_iff.mpr ⟨(hP_mem p hp).1, Finset.singleton_subset_iff.mpr (hP_mem p hp).2.1⟩
            have hdisjP : (P : Set (ℕ × ℕ)).PairwiseDisjoint (fun p ↦ ({p.1, p.2} : Finset ℕ)) := by
              intro p hp q hq hne
              change Disjoint _ _
              exact Finset.disjoint_iff_inter_eq_empty.mpr (hP_disj p hp q hq hne)
            have hcardU := Finset.card_biUnion hdisjP
            have hsum2 : ∑ p ∈ P, ({p.1, p.2} : Finset ℕ).card = 2 * P.card := by
              have hcon : ∀ p ∈ P, ({p.1, p.2} : Finset ℕ).card = 2 :=
                fun p hp ↦ Finset.card_pair (hP_mem p hp).2.2.1
              rw [Finset.sum_congr rfl hcon, Finset.sum_const, smul_eq_mul, mul_comm]
            have := Finset.card_le_card hU
            omega
          have hgoodR : (goodI.card : ℝ) ≤ 2 * (2 : ℝ) ^ (-((N / 7 : ℕ) : ℝ) / 3) * (2 : ℝ) ^ ((M - m : ℕ) : ℝ) := by
            have h1 : (goodI.card : ℝ) ≤ (3 : ℝ) ^ P.card * (2 : ℝ) ^ (I.card - 2 * P.card) := by
              exact_mod_cast hgoodI_card
            have h2 : (3 : ℝ) ^ P.card * (2 : ℝ) ^ (I.card - 2 * P.card) =
                ((3 : ℝ) / 4) ^ P.card * (2 : ℝ) ^ I.card := by
              have hsplit : (2 : ℝ) ^ (I.card - 2 * P.card) * (4 : ℝ) ^ P.card = (2 : ℝ) ^ I.card := by
                rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_add,
                  Nat.sub_add_cancel h2P_le]
              have h4pos : (4 : ℝ) ^ P.card ≠ 0 := by positivity
              rw [div_pow, ← hsplit]
              field_simp [h4pos]
            have h3 : ((3 : ℝ) / 4) ^ P.card ≤ ((3 : ℝ) / 4) ^ (N / 7) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hP_card
            rw [h2, hI_card] at h1
            rw [Real.rpow_natCast]
            calc (goodI.card : ℝ)
                ≤ ((3 : ℝ) / 4) ^ P.card * (2 : ℝ) ^ (M - m) := h1
              _ ≤ ((3 : ℝ) / 4) ^ (N / 7) * (2 : ℝ) ^ (M - m) := by gcongr
              _ ≤ (2 * (2 : ℝ) ^ (-((N / 7 : ℕ) : ℝ) / 3)) * (2 : ℝ) ^ (M - m) := by
                  gcongr; exact three_fourths_pow_le_two_rpow (N / 7)
          have hfinR : ((SF_F.filter (fun A ↦ x ∈ A)).card : ℝ) ≤
              (goodI.card : ℝ) * (2 : ℝ) ^ (Fout.card : ℝ) := by
            rw [Finset.card_powerset] at hinj
            rw [Real.rpow_natCast]
            exact_mod_cast hinj
          calc ((SF_F.filter (fun A ↦ x ∈ A)).card : ℝ)
              ≤ (goodI.card : ℝ) * (2 : ℝ) ^ (Fout.card : ℝ) := hfinR
            _ ≤ (2 * (2 : ℝ) ^ (-((N / 7 : ℕ) : ℝ) / 3) * (2 : ℝ) ^ ((M - m : ℕ) : ℝ)) *
                (2 : ℝ) ^ (Fout.card : ℝ) := by gcongr
        -- Sum over `x ∈ Icc 1 (N / 3)`!
        have hsum_x : (SF_F.card : ℝ) ≤
            (N : ℝ) * (2 * (2 : ℝ) ^ (-((N / 7 : ℕ) : ℝ) / 3) * (2 : ℝ) ^ ((M - m : ℕ) : ℝ) *
              (2 : ℝ) ^ (Fout.card : ℝ)) := by
          have h1 : (SF_F.card : ℝ) ≤ ∑ x ∈ Finset.Icc 1 (N / 3), ((SF_F.filter (fun A ↦ x ∈ A)).card : ℝ) := by
            rw [← Nat.cast_sum]
            exact_mod_cast (Finset.card_le_card hcover_x).trans Finset.card_biUnion_le
          calc (SF_F.card : ℝ)
              ≤ ∑ x ∈ Finset.Icc 1 (N / 3), ((SF_F.filter (fun A ↦ x ∈ A)).card : ℝ) := h1
            _ ≤ ∑ _x ∈ Finset.Icc 1 (N / 3),
                  (2 * (2 : ℝ) ^ (-((N / 7 : ℕ) : ℝ) / 3) * (2 : ℝ) ^ ((M - m : ℕ) : ℝ) *
                    (2 : ℝ) ^ (Fout.card : ℝ)) := Finset.sum_le_sum hper_x
            _ = ((Finset.Icc 1 (N / 3)).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (N : ℝ) * _ := by
                gcongr
                have : (Finset.Icc 1 (N / 3)).card ≤ N := by rw [Nat.card_Icc]; omega
                exact_mod_cast this
        calc (SF_F.card : ℝ)
            ≤ (2 * (N : ℝ)) * ((2 : ℝ) ^ (-((N / 7 : ℕ) : ℝ) / 3) * (2 : ℝ) ^ ((M - m : ℕ) : ℝ) *
                (2 : ℝ) ^ (Fout.card : ℝ)) := by linarith
          _ ≤ (2 : ℝ) ^ ((1 / 1000 : ℝ) * (N : ℝ)) *
                ((2 : ℝ) ^ (-((N / 7 : ℕ) : ℝ) / 3) * (2 : ℝ) ^ ((M - m : ℕ) : ℝ) *
                 (2 : ℝ) ^ (Fout.card : ℝ)) := by
              gcongr; linarith
          _ = (2 : ℝ) ^ ((1 / 1000 : ℝ) * (N : ℝ) + (-((N / 7 : ℕ) : ℝ) / 3) +
                ((M - m : ℕ) : ℝ) + (Fout.card : ℝ)) := by
              rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
                ← Real.rpow_add (by norm_num)]
              congr 1; ring
          _ ≤ (2 : ℝ) ^ ((1 / 2 - 1 / 5000 : ℝ) * (N : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have hN7 : (N : ℝ) / 7 - 1 ≤ ((N / 7 : ℕ) : ℝ) := by
                have : N ≤ 7 * (N / 7) + 6 := by omega
                have : (N : ℝ) ≤ 7 * ((N / 7 : ℕ) : ℝ) + 6 := by exact_mod_cast this
                linarith
              have hNR : (10000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10000
              dsimp only [η] at hMm_le
              linarith
      · -- Case 1: `|F_even| ≤ 54 * (1 / 10^4) * N`, and every `A ∈ SF_F` contains some even `e ∈ F_even`!
        let Feven := F.filter (fun a ↦ a % 2 = 0)
        have hcover_e : SF_F ⊆ Feven.biUnion (fun e ↦ SF_F.filter (fun A ↦ e ∈ A)) := by
          intro A hA
          rcases Finset.mem_filter.mp hA with ⟨hA_ex, hAF⟩
          rcases Finset.mem_sdiff.mp hA_ex with ⟨hA_sf, hA_not⟩
          have hnot_odd : A ∉ (oddInterval N).powerset := fun h ↦ hA_not (Finset.mem_union_left _ h)
          rw [Finset.mem_powerset] at hnot_odd
          have hex : ∃ e ∈ A, e ∉ oddInterval N := by
            by_contra hall; push Not at hall; exact hnot_odd hall
          rcases hex with ⟨e, heA, henotOdd⟩
          have heI : e ∈ Finset.Icc 1 N := (Finset.mem_powerset.mp (Finset.mem_filter.mp hA_sf).1) heA
          have heEven : e % 2 = 0 := by
            by_contra hodd
            exact henotOdd (Finset.mem_filter.mpr ⟨heI, by omega⟩)
          exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨hAF heA, heEven⟩,
            Finset.mem_filter.mpr ⟨hA, heA⟩⟩
        have hper_e : ∀ e ∈ Feven,
            ((SF_F.filter (fun A ↦ e ∈ A)).card : ℝ) ≤
              2 * (2 : ℝ) ^ (-((N / 9 : ℕ) : ℝ) / 3) * (2 : ℝ) ^ ((oddInterval N).card : ℝ) *
                (2 : ℝ) ^ (Feven.card : ℝ) := by
          intro e he
          have heI := Finset.mem_Icc.mp (hF_sub (Finset.mem_filter.mp he).1)
          have heEven := (Finset.mem_filter.mp he).2
          obtain ⟨P, hP_card, hP_mem, hP_disj⟩ :=
            exists_odd_forbidden_pairs (by omega : 1000 ≤ N) (by omega) heI.2 heEven
          let goodOdd := (oddInterval N).powerset.filter (fun S ↦ ∀ p ∈ P, ¬ (p.1 ∈ S ∧ p.2 ∈ S))
          have hgoodOdd_card : goodOdd.card ≤ 3 ^ P.card * 2 ^ ((oddInterval N).card - 2 * P.card) :=
            card_subsets_avoiding_prod_pairs (oddInterval N) P
              (fun p hp ↦ (hP_mem p hp).1) (fun p hp ↦ (hP_mem p hp).2.1)
              (fun p hp ↦ (hP_mem p hp).2.2.1) hP_disj
          have hinj : (SF_F.filter (fun A ↦ e ∈ A)).card ≤ goodOdd.card * Feven.powerset.card := by
            rw [← Finset.card_product]
            have hsub : (SF_F.filter (fun A ↦ e ∈ A)).image (fun A ↦ (A ∩ oddInterval N, A ∩ Feven)) ⊆
                goodOdd ×ˢ Feven.powerset := by
              intro q hq
              rcases Finset.mem_image.mp hq with ⟨A, hA, rfl⟩
              rcases Finset.mem_filter.mp hA with ⟨hA_SF, heA⟩
              rcases Finset.mem_filter.mp hA_SF with ⟨hA_ex, _⟩
              have hA_sf : IsSumFreeFinset A := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hA_ex).1).2
              refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, fun p hp ⟨h1, h2⟩ ↦ ?_⟩,
                Finset.mem_powerset.mpr Finset.inter_subset_right⟩
              have hp1 : p.1 ∈ A := (Finset.mem_inter.mp h1).1
              have hp2 : p.2 ∈ A := (Finset.mem_inter.mp h2).1
              rcases (hP_mem p hp).2.2.2 with hadd | hsum
              · exact hA_sf p.1 hp1 e heA (hadd ▸ hp2)
              · exact hA_sf p.1 hp1 p.2 hp2 (hsum ▸ heA)
            rw [← Finset.card_image_of_injOn (s := SF_F.filter (fun A ↦ e ∈ A))
                (f := fun A ↦ (A ∩ oddInterval N, A ∩ Feven))]
            · exact Finset.card_le_card hsub
            · intro A₁ hA₁ A₂ hA₂ hEq
              dsimp only at hEq; simp only [Prod.mk.injEq] at hEq
              have hA₁F : A₁ ⊆ F := (Finset.mem_filter.mp (Finset.mem_filter.mp hA₁).1).2
              have hA₂F : A₂ ⊆ F := (Finset.mem_filter.mp (Finset.mem_filter.mp hA₂).1).2
              ext z
              by_cases hz : z ∈ oddInterval N
              · simpa [Finset.mem_inter, hz] using Finset.ext_iff.mp hEq.1 z
              · constructor
                · intro hz1
                  have hzF := hA₁F hz1
                  have hzEv : z ∈ Feven := Finset.mem_filter.mpr ⟨hzF, by
                    by_contra hodd; exact hz (Finset.mem_filter.mpr ⟨hF_sub hzF, by omega⟩)⟩
                  have hmem2 : z ∈ A₂ ∩ Feven :=
                    (Finset.ext_iff.mp hEq.2 z).mp (Finset.mem_inter.mpr ⟨hz1, hzEv⟩)
                  exact (Finset.mem_inter.mp hmem2).1
                · intro hz2
                  have hzF := hA₂F hz2
                  have hzEv : z ∈ Feven := Finset.mem_filter.mpr ⟨hzF, by
                    by_contra hodd; exact hz (Finset.mem_filter.mpr ⟨hF_sub hzF, by omega⟩)⟩
                  have hmem1 : z ∈ A₁ ∩ Feven :=
                    (Finset.ext_iff.mp hEq.2 z).mpr (Finset.mem_inter.mpr ⟨hz2, hzEv⟩)
                  exact (Finset.mem_inter.mp hmem1).1
          have h2P_le : 2 * P.card ≤ (oddInterval N).card := by
            have hU : P.biUnion (fun p ↦ ({p.1, p.2} : Finset ℕ)) ⊆ oddInterval N :=
              Finset.biUnion_subset.mpr fun p hp ↦
                Finset.insert_subset_iff.mpr ⟨(hP_mem p hp).1, Finset.singleton_subset_iff.mpr (hP_mem p hp).2.1⟩
            have hdisjP : (P : Set (ℕ × ℕ)).PairwiseDisjoint (fun p ↦ ({p.1, p.2} : Finset ℕ)) := by
              intro p hp q hq hne
              change Disjoint _ _
              exact Finset.disjoint_iff_inter_eq_empty.mpr (hP_disj p hp q hq hne)
            have hcardU := Finset.card_biUnion hdisjP
            have hsum2 : ∑ p ∈ P, ({p.1, p.2} : Finset ℕ).card = 2 * P.card := by
              have hcon : ∀ p ∈ P, ({p.1, p.2} : Finset ℕ).card = 2 :=
                fun p hp ↦ Finset.card_pair (hP_mem p hp).2.2.1
              rw [Finset.sum_congr rfl hcon, Finset.sum_const, smul_eq_mul, mul_comm]
            have := Finset.card_le_card hU
            omega
          have hgoodR : (goodOdd.card : ℝ) ≤
              2 * (2 : ℝ) ^ (-((N / 9 : ℕ) : ℝ) / 3) * (2 : ℝ) ^ ((oddInterval N).card : ℝ) := by
            have h1 : (goodOdd.card : ℝ) ≤ (3 : ℝ) ^ P.card * (2 : ℝ) ^ ((oddInterval N).card - 2 * P.card) := by
              exact_mod_cast hgoodOdd_card
            have h2 : (3 : ℝ) ^ P.card * (2 : ℝ) ^ ((oddInterval N).card - 2 * P.card) =
                ((3 : ℝ) / 4) ^ P.card * (2 : ℝ) ^ (oddInterval N).card := by
              have hsplit : (2 : ℝ) ^ ((oddInterval N).card - 2 * P.card) * (4 : ℝ) ^ P.card =
                  (2 : ℝ) ^ (oddInterval N).card := by
                rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_add,
                  Nat.sub_add_cancel h2P_le]
              have h4pos : (4 : ℝ) ^ P.card ≠ 0 := by positivity
              rw [div_pow, ← hsplit]
              field_simp [h4pos]
            have h3 : ((3 : ℝ) / 4) ^ P.card ≤ ((3 : ℝ) / 4) ^ (N / 9) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hP_card
            rw [h2] at h1
            rw [Real.rpow_natCast]
            calc (goodOdd.card : ℝ)
                ≤ ((3 : ℝ) / 4) ^ P.card * (2 : ℝ) ^ (oddInterval N).card := h1
              _ ≤ ((3 : ℝ) / 4) ^ (N / 9) * (2 : ℝ) ^ (oddInterval N).card := by gcongr
              _ ≤ (2 * (2 : ℝ) ^ (-((N / 9 : ℕ) : ℝ) / 3)) * (2 : ℝ) ^ (oddInterval N).card := by
                  gcongr; exact three_fourths_pow_le_two_rpow (N / 9)
          have hfinR : ((SF_F.filter (fun A ↦ e ∈ A)).card : ℝ) ≤
              (goodOdd.card : ℝ) * (2 : ℝ) ^ (Feven.card : ℝ) := by
            rw [Finset.card_powerset] at hinj
            rw [Real.rpow_natCast]
            exact_mod_cast hinj
          calc ((SF_F.filter (fun A ↦ e ∈ A)).card : ℝ)
              ≤ (goodOdd.card : ℝ) * (2 : ℝ) ^ (Feven.card : ℝ) := hfinR
            _ ≤ (2 * (2 : ℝ) ^ (-((N / 9 : ℕ) : ℝ) / 3) * (2 : ℝ) ^ ((oddInterval N).card : ℝ)) *
                (2 : ℝ) ^ (Feven.card : ℝ) := by gcongr
        have hsum_e : (SF_F.card : ℝ) ≤
            (N : ℝ) * (2 * (2 : ℝ) ^ (-((N / 9 : ℕ) : ℝ) / 3) * (2 : ℝ) ^ ((oddInterval N).card : ℝ) *
              (2 : ℝ) ^ (Feven.card : ℝ)) := by
          have h1 : (SF_F.card : ℝ) ≤ ∑ e ∈ Feven, ((SF_F.filter (fun A ↦ e ∈ A)).card : ℝ) := by
            rw [← Nat.cast_sum]
            exact_mod_cast (Finset.card_le_card hcover_e).trans Finset.card_biUnion_le
          calc (SF_F.card : ℝ)
              ≤ ∑ e ∈ Feven, ((SF_F.filter (fun A ↦ e ∈ A)).card : ℝ) := h1
            _ ≤ ∑ _e ∈ Feven,
                  (2 * (2 : ℝ) ^ (-((N / 9 : ℕ) : ℝ) / 3) * (2 : ℝ) ^ ((oddInterval N).card : ℝ) *
                    (2 : ℝ) ^ (Feven.card : ℝ)) := Finset.sum_le_sum hper_e
            _ = (Feven.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (N : ℝ) * _ := by
                gcongr
                have : Feven.card ≤ N := by
                  have hsub : Feven ⊆ Finset.Icc 1 N := (Finset.filter_subset _ _).trans hF_sub
                  calc Feven.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hsub
                    _ = N := by rw [Nat.card_Icc]; omega
                exact_mod_cast this
        calc (SF_F.card : ℝ)
            ≤ (2 * (N : ℝ)) * ((2 : ℝ) ^ (-((N / 9 : ℕ) : ℝ) / 3) * (2 : ℝ) ^ ((oddInterval N).card : ℝ) *
                (2 : ℝ) ^ (Feven.card : ℝ)) := by linarith
          _ ≤ (2 : ℝ) ^ ((1 / 1000 : ℝ) * (N : ℝ)) *
                ((2 : ℝ) ^ (-((N / 9 : ℕ) : ℝ) / 3) * (2 : ℝ) ^ ((oddInterval N).card : ℝ) *
                 (2 : ℝ) ^ (Feven.card : ℝ)) := by gcongr; linarith
          _ = (2 : ℝ) ^ ((1 / 1000 : ℝ) * (N : ℝ) + (-((N / 9 : ℕ) : ℝ) / 3) +
                ((oddInterval N).card : ℝ) + (Feven.card : ℝ)) := by
              rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
                ← Real.rpow_add (by norm_num)]
              congr 1; ring
          _ ≤ (2 : ℝ) ^ ((1 / 2 - 1 / 5000 : ℝ) * (N : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have hN9 : (N : ℝ) / 9 - 1 ≤ ((N / 9 : ℕ) : ℝ) := by
                have : N ≤ 9 * (N / 9) + 8 := by omega
                have : (N : ℝ) ≤ 9 * ((N / 9 : ℕ) : ℝ) + 8 := by exact_mod_cast this
                linarith
              have hodd_le : ((oddInterval N).card : ℝ) ≤ (N : ℝ) / 2 + 1 := by
                rw [oddInterval_card]
                have : 2 * ((N + 1) / 2) ≤ N + 1 := by omega
                have : 2 * (((N + 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast this
                linarith
              have hNR : (10000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10000
              linarith
  -- Sum over all `F ∈ ℱ`!
  have hcover_ℱ : Except ⊆ ℱ.biUnion (fun F ↦ Except.filter (fun A ↦ A ⊆ F)) := by
    intro A hA
    obtain ⟨F, hF, hAF⟩ := hℱ_cov A (Finset.mem_sdiff.mp hA).1
    exact Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_filter.mpr ⟨hA, hAF⟩⟩
  have hsum_ℱ : (Except.card : ℝ) ≤ ∑ F ∈ ℱ, ((Except.filter (fun A ↦ A ⊆ F)).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (Finset.card_le_card hcover_ℱ).trans Finset.card_biUnion_le
  calc (Except.card : ℝ)
      ≤ ∑ F ∈ ℱ, ((Except.filter (fun A ↦ A ⊆ F)).card : ℝ) := hsum_ℱ
    _ ≤ ∑ _F ∈ ℱ, (2 : ℝ) ^ ((1 / 2 - 1 / 5000 : ℝ) * (N : ℝ)) := Finset.sum_le_sum hF_bound
    _ = (ℱ.card : ℝ) * (2 : ℝ) ^ ((1 / 2 - 1 / 5000 : ℝ) * (N : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (γ * (N : ℝ)) * (2 : ℝ) ^ ((1 / 2 - 1 / 5000 : ℝ) * (N : ℝ)) := by gcongr
    _ = (2 : ℝ) ^ ((1 / 2 - 1 / 10000 : ℝ) * (N : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp only [γ]; ring

/-- Overlap bound: at most `2 ^ (N / 3 + 2)` sum-free sets are both purely odd and in `upperThirdSF N`. -/
lemma card_odd_inter_upperThird_le (N : ℕ) :
    (((oddInterval N).powerset ∩ upperThirdSF N).card : ℝ) ≤ (2 : ℝ) ^ (((N / 3 + 2 : ℕ) : ℝ)) := by
  let S := (oddInterval N).filter (fun x ↦ N + 1 ≤ 3 * x)
  have hsub : (oddInterval N).powerset ∩ upperThirdSF N ⊆ S.powerset := by
    intro A hA
    rcases Finset.mem_inter.mp hA with ⟨hA_odd, hA_up⟩
    rw [Finset.mem_powerset] at hA_odd ⊢
    intro x hx
    exact Finset.mem_filter.mpr ⟨hA_odd hx, (Finset.mem_filter.mp hA_up).2 x hx⟩
  have hScard : S.card ≤ N / 3 + 2 := by
    -- Inject `S` into `range (N / 3 + 2)` via `x ↦ (x - (N / 3)) / 2`!
    have himg : S.image (fun x ↦ (x - N / 3) / 2) ⊆ Finset.range (N / 3 + 2) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hxOdd, hx3⟩
      have hxI := Finset.mem_Icc.mp (Finset.mem_filter.mp hxOdd).1
      rw [Finset.mem_range]; omega
    have hinj : Set.InjOn (fun x ↦ (x - N / 3) / 2) (S : Set ℕ) := by
      intro x₁ hx₁ x₂ hx₂ hEq
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).2
      have h3 := (Finset.mem_filter.mp hx₁).2
      have h4 := (Finset.mem_filter.mp hx₂).2
      dsimp only at hEq
      omega
    calc S.card = (S.image (fun x ↦ (x - N / 3) / 2)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (N / 3 + 2)).card := Finset.card_le_card himg
      _ = N / 3 + 2 := Finset.card_range _
  have hnat : ((oddInterval N).powerset ∩ upperThirdSF N).card ≤ 2 ^ (N / 3 + 2) := by
    calc ((oddInterval N).powerset ∩ upperThirdSF N).card
        ≤ S.powerset.card := Finset.card_le_card hsub
      _ = 2 ^ S.card := Finset.card_powerset S
      _ ≤ 2 ^ (N / 3 + 2) := Nat.pow_le_pow_right (by omega) hScard
  rw [Real.rpow_natCast]
  exact_mod_cast hnat

/-- Exact inclusion-exclusion identity for `f N`. -/
lemma f_eq_odd_add_upper_sub_inter_add_except (N : ℕ) :
    (f N : ℝ) = ((oddInterval N).powerset.card : ℝ) + ((upperThirdSF N).card : ℝ) -
      (((oddInterval N).powerset ∩ upperThirdSF N).card : ℝ) +
      (((sumFreeSets N \ ((oddInterval N).powerset ∪ upperThirdSF N)).card) : ℝ) := by
  have hsubU : (oddInterval N).powerset ∪ upperThirdSF N ⊆ sumFreeSets N :=
    Finset.union_subset (odd_subset_sumFreeSets N) (Finset.filter_subset _ _)
  have h1 := Finset.card_sdiff_add_card_eq_card hsubU
  have h2 := Finset.card_union_add_card_inter (oddInterval N).powerset (upperThirdSF N)
  have h1R : (((sumFreeSets N \ ((oddInterval N).powerset ∪ upperThirdSF N)).card) : ℝ) +
      ((((oddInterval N).powerset ∪ upperThirdSF N).card) : ℝ) = (f N : ℝ) := by
    unfold f; exact_mod_cast h1
  have h2R : ((((oddInterval N).powerset ∪ upperThirdSF N).card) : ℝ) +
      (((oddInterval N).powerset ∩ upperThirdSF N).card : ℝ) =
      ((oddInterval N).powerset.card : ℝ) + ((upperThirdSF N).card : ℝ) := by
    exact_mod_cast h2
  linarith

/-- Helper: for any `c > 0`, `2 ^ (-c * (n : ℝ)) → 0` as `n → ∞`. -/
lemma tendsto_two_rpow_neg_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-c * (n : ℝ))) atTop (𝓝 0) := by
  have hEq : (fun n : ℕ ↦ (2 : ℝ) ^ (-c * (n : ℝ))) = (fun n : ℕ ↦ ((2 : ℝ) ^ (-c)) ^ n) := by
    ext n; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [hEq]
  refine tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

/-- **Full Cameron–Erdős Asymptotic Theorem (Green 2004 / Sapozhenko 2003):**
There exist positive constants `c₀, c₁ > 0` such that
`f(2m) / 2^m → c₀` and `f(2m + 1) / 2^((2m + 1) / 2) → c₁`. -/
theorem erdos_748_asymptotic :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      Tendsto (fun m : ℕ ↦ (f (2 * m) : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 c₀) ∧
      Tendsto (fun m : ℕ ↦ (f (2 * m + 1) : ℝ) / (2 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2))
        atTop (𝓝 c₁) := by
  obtain ⟨c, hc0, hEx⟩ := corollary13_exceptions
  let c₀ : ℝ := 2 + ∑' k : ℕ, w (2 * k)
  let c₁ : ℝ := 2 * Real.sqrt 2 + ∑' k : ℕ, w (2 * k + 1)
  have hc₀_pos : 0 < c₀ := by
    have : 0 ≤ ∑' k : ℕ, w (2 * k) := tsum_nonneg (fun k ↦ w_nonneg _)
    linarith
  have hc₁_pos : 0 < c₁ := by
    have h1 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h2 : 0 ≤ ∑' k : ℕ, w (2 * k + 1) := tsum_nonneg (fun k ↦ w_nonneg _)
    linarith
  -- Error ratio `inter / 2^(N/2) → 0`
  have hinter_zero : Tendsto
      (fun N : ℕ ↦ (((oddInterval N).powerset ∩ upperThirdSF N).card : ℝ) / (2 : ℝ) ^ ((N : ℝ) / 2))
      atTop (𝓝 0) := by
    have hlim4 : Tendsto (fun N : ℕ ↦ 4 * (2 : ℝ) ^ (-(1 / 6 : ℝ) * (N : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_two_rpow_neg_mul (show (0 : ℝ) < 1 / 6 by norm_num)).const_mul 4
    refine squeeze_zero (fun N ↦ by positivity) (fun N ↦ ?_) hlim4
    have h1 := card_odd_inter_upperThird_le N
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((N : ℝ) / 2) := by positivity
    rw [div_le_iff₀ hpos]
    calc (((oddInterval N).powerset ∩ upperThirdSF N).card : ℝ)
        ≤ (2 : ℝ) ^ (((N / 3 + 2 : ℕ) : ℝ)) := h1
      _ ≤ (2 : ℝ) ^ ((N : ℝ) / 3 + 2) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          push_cast
          have : 3 * (N / 3) ≤ N := Nat.mul_div_le N 3
          have : 3 * ((N / 3 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
          linarith
      _ = 4 * (2 : ℝ) ^ (-(1 / 6 : ℝ) * (N : ℝ)) * (2 : ℝ) ^ ((N : ℝ) / 2) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, mul_assoc,
            ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1; ring
  -- Error ratio `except / 2^(N/2) → 0`
  have hex_zero : Tendsto
      (fun N : ℕ ↦ (((sumFreeSets N \ ((oddInterval N).powerset ∪ upperThirdSF N)).card) : ℝ) /
        (2 : ℝ) ^ ((N : ℝ) / 2))
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun N ↦ by positivity) ?_
      (tendsto_two_rpow_neg_mul hc0)
    filter_upwards [hEx] with N hN
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((N : ℝ) / 2))]
    calc (((sumFreeSets N \ ((oddInterval N).powerset ∪ upperThirdSF N)).card) : ℝ)
        ≤ (2 : ℝ) ^ ((1 / 2 - c) * (N : ℝ)) := hN
      _ = (2 : ℝ) ^ (-c * (N : ℝ)) * (2 : ℝ) ^ ((N : ℝ) / 2) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have h2m_atTop : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  have h2m1_atTop : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
  refine ⟨c₀, c₁, hc₀_pos, hc₁_pos, ?_, ?_⟩
  · -- Even subsequence `N = 2 * m`
    have hdecomp : ∀ m : ℕ, (f (2 * m) : ℝ) / (2 : ℝ) ^ m =
        1 + ((upperThirdSF (2 * m)).card : ℝ) / (2 : ℝ) ^ (m : ℝ) -
        (((oddInterval (2 * m)).powerset ∩ upperThirdSF (2 * m)).card : ℝ) /
          (2 : ℝ) ^ (((2 * m : ℕ) : ℝ) / 2) +
        (((sumFreeSets (2 * m) \ ((oddInterval (2 * m)).powerset ∪ upperThirdSF (2 * m))).card) : ℝ) /
          (2 : ℝ) ^ (((2 * m : ℕ) : ℝ) / 2) := by
      intro m
      have hpow : (2 : ℝ) ^ (((2 * m : ℕ) : ℝ) / 2) = (2 : ℝ) ^ m := by
        rw [← Real.rpow_natCast]; congr 1; push_cast; ring
      have hodd : ((oddInterval (2 * m)).powerset.card : ℝ) = (2 : ℝ) ^ m := by
        rw [Finset.card_powerset, oddInterval_card, show (2 * m + 1) / 2 = m by omega]; push_cast; rfl
      rw [f_eq_odd_add_upper_sub_inter_add_except (2 * m), hpow, Real.rpow_natCast, hodd]
      have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [hpos]
    simp_rw [hdecomp]
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).add upperThirdSF_tendsto_even).sub
      (hinter_zero.comp h2m_atTop) |>.add (hex_zero.comp h2m_atTop)
    have hc₀_eq : (1 : ℝ) + (1 + ∑' k : ℕ, w (2 * k)) - 0 + 0 = c₀ := by dsimp only [c₀]; ring
    rw [hc₀_eq] at hlim
    exact hlim
  · -- Odd subsequence `N = 2 * m + 1`
    have hdecomp : ∀ m : ℕ,
        (f (2 * m + 1) : ℝ) / (2 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) =
        Real.sqrt 2 +
        ((upperThirdSF (2 * m + 1)).card : ℝ) / (2 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) -
        (((oddInterval (2 * m + 1)).powerset ∩ upperThirdSF (2 * m + 1)).card : ℝ) /
          (2 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) +
        (((sumFreeSets (2 * m + 1) \
          ((oddInterval (2 * m + 1)).powerset ∪ upperThirdSF (2 * m + 1))).card) : ℝ) /
          (2 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) := by
      intro m
      have hodd : ((oddInterval (2 * m + 1)).powerset.card : ℝ) /
          (2 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) = Real.sqrt 2 := by
        rw [Finset.card_powerset, oddInterval_card, show (2 * m + 1 + 1) / 2 = m + 1 by omega]
        push_cast
        rw [← Real.rpow_natCast, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        have hexp : ((m + 1 : ℕ) : ℝ) - (2 * (m : ℝ) + 1) / 2 = 1 / 2 := by push_cast; ring
        rw [hexp, Real.sqrt_eq_rpow]
      rw [f_eq_odd_add_upper_sub_inter_add_except (2 * m + 1), add_div, sub_div, add_div, hodd]
    simp_rw [hdecomp]
    have hlim := ((tendsto_const_nhds (x := Real.sqrt 2)).add upperThirdSF_tendsto_odd).sub
      (hinter_zero.comp h2m1_atTop) |>.add (hex_zero.comp h2m1_atTop)
    have hc₁_eq : Real.sqrt 2 + (Real.sqrt 2 + ∑' k : ℕ, w (2 * k + 1)) - 0 + 0 = c₁ := by
      dsimp only [c₁]; ring
    rw [hc₁_eq] at hlim
    exact hlim

/-- **Cameron–Erdős Conjecture (Green 2004 / Sapozhenko 2003):**
There is a constant `C` such that `f(n) ≤ C * 2^(n/2)` for all `n : ℕ`. -/
theorem erdos_748_green_sapozhenko :
    ∃ C : ℝ, ∀ n : ℕ, (f n : ℝ) ≤ C * (2 : ℝ) ^ ((n : ℝ) / 2) := by
  obtain ⟨C₁, _, hUp⟩ := upperThirdSF_card_le
  obtain ⟨c, hc0, hEx⟩ := corollary13_exceptions
  rw [Filter.eventually_atTop] at hEx
  rcases hEx with ⟨N₀, hN₀⟩
  let C_tail : ℝ := Real.sqrt 2 + C₁ + 1
  let C : ℝ := max C_tail (∑ n ∈ Finset.range N₀, (f n : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 2))
  refine ⟨C, fun n ↦ ?_⟩
  by_cases hn : N₀ ≤ n
  · have h1 := f_eq_odd_add_upper_sub_inter_add_except n
    have hodd : ((oddInterval n).powerset.card : ℝ) ≤ Real.sqrt 2 * (2 : ℝ) ^ ((n : ℝ) / 2) := by
      rw [Finset.card_powerset, oddInterval_card]
      push_cast
      rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : 2 * ((n + 1) / 2) ≤ n + 1 := by omega
      have : 2 * (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hup := hUp n
    have hex : (((sumFreeSets n \ ((oddInterval n).powerset ∪ upperThirdSF n)).card) : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) / 2) := by
      refine (hN₀ n hn).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    have hinter_nn : (0 : ℝ) ≤ (((oddInterval n).powerset ∩ upperThirdSF n).card : ℝ) :=
      Nat.cast_nonneg _
    have hC_ge : C_tail ≤ C := le_max_left _ _
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 2) := by positivity
    have hbd : (f n : ℝ) ≤ C_tail * (2 : ℝ) ^ ((n : ℝ) / 2) := by
      dsimp only [C_tail]; linarith
    exact hbd.trans (mul_le_mul_of_nonneg_right hC_ge h2pos.le)
  · have hmem : n ∈ Finset.range N₀ := Finset.mem_range.mpr (by omega)
    have hsum_le : (f n : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 2) ≤
        ∑ j ∈ Finset.range N₀, (f j : ℝ) / (2 : ℝ) ^ ((j : ℝ) / 2) :=
      Finset.single_le_sum (f := fun j : ℕ ↦ (f j : ℝ) / (2 : ℝ) ^ ((j : ℝ) / 2))
        (fun j _ ↦ by positivity) hmem
    have hle : (f n : ℝ) / (2 : ℝ) ^ ((n : ℝ) / 2) ≤ C := hsum_le.trans (le_max_right _ _)
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 2))).mp hle

/-- **Asymptotic Theta form of Cameron–Erdős:** `f(n) = Θ(2^(n/2))`. -/
theorem erdos_748_isTheta :
    (fun n : ℕ ↦ (f n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) / 2)) := by
  obtain ⟨C, hC⟩ := erdos_748_green_sapozhenko
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨max C 1, Eventually.of_forall fun n ↦ ?_⟩,
    Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun n ↦ ?_⟩⟩
  · rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact (hC n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact erdos_748_lower_bound n

/-- **Erdős Problem #748 (Logarithmic Form, FormalConjectures exact target):**
`log₂(f(n)) / n → 1 / 2` as `n → ∞`. -/
theorem erdos_748 :
    Tendsto (fun n : ℕ ↦ Real.logb 2 (f n) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
  obtain ⟨C, hC⟩ := erdos_748_green_sapozhenko
  let C' : ℝ := max C 2
  have hC'_pos : 0 < C' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hupper : Tendsto (fun n : ℕ ↦ (1 : ℝ) / 2 + Real.logb 2 C' / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
    have h0 : Tendsto (fun n : ℕ ↦ Real.logb 2 C' / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.add h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlb : (2 : ℝ) ^ ((n : ℝ) / 2) ≤ (f n : ℝ) := erdos_748_lower_bound n
    have hlog : (n : ℝ) / 2 ≤ Real.logb 2 (f n) := by
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hlb
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
    rw [le_div_iff₀ hn_pos]
    linarith
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hf_pos : (0 : ℝ) < (f n : ℝ) := lt_of_lt_of_le (by positivity) (erdos_748_lower_bound n)
    have hub : (f n : ℝ) ≤ C' * (2 : ℝ) ^ ((n : ℝ) / 2) :=
      (hC n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hlog : Real.logb 2 (f n) ≤ Real.logb 2 C' + (n : ℝ) / 2 := by
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hf_pos hub
      rw [Real.logb_mul hC'_pos.ne' (by positivity), Real.logb_rpow (by norm_num) (by norm_num)] at h
      exact h
    rw [div_le_iff₀ hn_pos, add_mul, div_mul_cancel₀ _ hn_pos.ne']
    linarith

end JSP000616
