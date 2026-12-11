import JSP000616.Defs
import Mathlib.Combinatorics.Additive.VerySmallDoubling

open Filter Real Finset
open scoped Pointwise

namespace JSP000616

/-! ### Section 4 of Green (2004): Structure of almost sum-free sets -/

/-- The set of `K`-popular differences of a finite subset `A` of an additive commutative group. -/
noncomputable def popDiff {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (K : ℝ) : Finset G :=
  open scoped Classical in
  (A - A).filter (fun d ↦ K ≤ ((A.filter (fun a ↦ a - d ∈ A)).card : ℝ))

lemma mem_popDiff_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {K : ℝ} {d : G} :
    d ∈ popDiff A K ↔ d ∈ A - A ∧ K ≤ ((A.filter (fun a ↦ a - d ∈ A)).card : ℝ) := by
  classical
  simp [popDiff]

/-- Popular differences are symmetric: `d ∈ popDiff A K ↔ -d ∈ popDiff A K`. -/
lemma neg_mem_popDiff_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {K : ℝ} {d : G} :
    -d ∈ popDiff A K ↔ d ∈ popDiff A K := by
  have hrep : ∀ x : G, (A.filter (fun a ↦ a - (-x) ∈ A)).card =
      (A.filter (fun a ↦ a - x ∈ A)).card := by
    intro x
    refine Finset.card_bij (fun a _ ↦ a + x) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨by simpa [sub_neg_eq_add] using ha.2, by simpa using ha.1⟩
    · intro a₁ _ a₂ _ h; exact add_right_cancel h
    · intro b hb
      rw [Finset.mem_filter] at hb
      refine ⟨b - x, Finset.mem_filter.mpr ⟨hb.2, by simpa [sub_neg_eq_add] using hb.1⟩,
        sub_add_cancel b x⟩
  have hsub : ∀ x : G, -x ∈ A - A ↔ x ∈ A - A := by
    intro x
    simp only [Finset.mem_sub]
    constructor
    · rintro ⟨a, ha, b, hb, h⟩; exact ⟨b, hb, a, ha, by rw [← neg_sub, h, neg_neg]⟩
    · rintro ⟨a, ha, b, hb, h⟩; exact ⟨b, hb, a, ha, by rw [← neg_sub, h]⟩
  simp only [mem_popDiff_iff, hsub, hrep]

lemma popDiff_anti {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) {K₁ K₂ : ℝ} (hK : K₁ ≤ K₂) :
    popDiff A K₂ ⊆ popDiff A K₁ := by
  intro d hd
  rw [mem_popDiff_iff] at hd ⊢
  exact ⟨hd.1, hK.trans hd.2⟩

/-- Embed a finset of naturals into `ℤ`. -/
def toIntFinset (A : Finset ℕ) : Finset ℤ :=
  A.image (fun n : ℕ ↦ (n : ℤ))

lemma toIntFinset_card (A : Finset ℕ) : (toIntFinset A).card = A.card :=
  Finset.card_image_of_injective A (fun _ _ h ↦ Int.natCast_inj.mp h)

lemma mem_toIntFinset {A : Finset ℕ} {n : ℕ} : (n : ℤ) ∈ toIntFinset A ↔ n ∈ A := by
  simp [toIntFinset]

/-- Lemma 8 of Green (2004): bounding popular differences of an almost sum-free set `A ⊆ [1, N]`. -/
lemma lemma8_popDiff_bound {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    {ε : ℝ} (hε : 0 < ε) (htrip : ((additiveTriples A).card : ℝ) ≤ ε * (N : ℝ) ^ 2) :
    (1 / 2 : ℝ) * ((popDiff (toIntFinset A) (ε ^ ((1 : ℝ) / 2) * N)).card : ℝ) + (A.card : ℝ) ≤
      (N : ℝ) * (1 + ε ^ ((1 : ℝ) / 2)) + 1 / 2 := by
  set K : ℝ := ε ^ ((1 : ℝ) / 2) * N
  set AZ := toIntFinset A
  set D := popDiff AZ K
  set Dpos := D.filter (fun d : ℤ ↦ 0 < d)
  set Dneg := D.filter (fun d : ℤ ↦ d < 0)
  have hneg_card : Dneg.card = Dpos.card := by
    refine Finset.card_bij (fun d _ ↦ -d) ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter] at hd ⊢
      exact ⟨neg_mem_popDiff_iff.mpr hd.1, neg_pos.mpr hd.2⟩
    · intro d₁ _ d₂ _ h; exact neg_inj.mp h
    · intro d hd
      rw [Finset.mem_filter] at hd
      exact ⟨-d, Finset.mem_filter.mpr ⟨neg_mem_popDiff_iff.mpr hd.1, neg_lt_zero.mpr hd.2⟩,
        neg_neg d⟩
  have hD_le : D.card ≤ 2 * Dpos.card + 1 := by
    have hsub : D ⊆ Dpos ∪ Dneg ∪ {0} := by
      intro d hd
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Dpos, Dneg]
      rcases lt_trichotomy d 0 with hlt | rfl | hgt
      · left; right; exact ⟨hd, hlt⟩
      · right; rfl
      · left; left; exact ⟨hd, hgt⟩
    calc D.card ≤ (Dpos ∪ Dneg ∪ {0}).card := Finset.card_le_card hsub
      _ ≤ (Dpos ∪ Dneg).card + ({0} : Finset ℤ).card := Finset.card_union_le _ _
      _ ≤ Dpos.card + Dneg.card + 1 := by
          simp only [Finset.card_singleton]; gcongr; exact Finset.card_union_le _ _
      _ = 2 * Dpos.card + 1 := by rw [hneg_card]; ring
  -- Bound `|(Dpos ∩ AZ)|` using `additiveTriples A`
  have hDpos_inter : ((Dpos ∩ AZ).card : ℝ) ≤ ε ^ ((1 : ℝ) / 2) * N := by
    by_cases hN0 : N = 0
    · subst hN0
      have hAe : A = ∅ := Finset.subset_empty.mp (by simpa using hA)
      simp [Dpos, D, AZ, toIntFinset, hAe]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
    have hKpos : 0 < K := by positivity
    -- Every `d ∈ Dpos ∩ AZ` contributes at least `K` additive triples `(d.toNat, (a-d).toNat, a.toNat)`
    have hsum_le : ∑ d ∈ Dpos ∩ AZ, ((AZ.filter (fun a ↦ a - d ∈ AZ)).card : ℝ) ≤
        ((additiveTriples A).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast (by
        let fibers : ℤ → Finset (ℕ × ℕ × ℕ) := fun d ↦
          (AZ.filter (fun a ↦ a - d ∈ AZ)).image (fun a ↦ (d.toNat, (a - d).toNat, a.toNat))
        have hdisj : ((Dpos ∩ AZ : Finset ℤ) : Set ℤ).PairwiseDisjoint fibers := by
          intro d₁ hd₁ d₂ hd₂ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro t ht₁ ht₂
          rcases Finset.mem_image.mp ht₁ with ⟨a₁, _, rfl⟩
          rcases Finset.mem_image.mp ht₂ with ⟨a₂, _, hEq⟩
          have hd1pos : 0 < d₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp hd₁).1).2
          have hd2pos : 0 < d₂ := (Finset.mem_filter.mp (Finset.mem_inter.mp hd₂).1).2
          have h1 : d₁.toNat = d₂.toNat := (congrArg Prod.fst hEq).symm
          have : d₁ = d₂ := by omega
          exact hne this
        have hsub : (Dpos ∩ AZ).biUnion fibers ⊆ additiveTriples A := by
          intro t ht
          rcases Finset.mem_biUnion.mp ht with ⟨d, hd, htd⟩
          rcases Finset.mem_image.mp htd with ⟨a, ha, rfl⟩
          have hdpos : 0 < d := (Finset.mem_filter.mp (Finset.mem_inter.mp hd).1).2
          have hdAZ : d ∈ AZ := (Finset.mem_inter.mp hd).2
          rcases Finset.mem_filter.mp ha with ⟨haAZ, hadAZ⟩
          rcases Finset.mem_image.mp hdAZ with ⟨dn, hdn, rfl⟩
          rcases Finset.mem_image.mp haAZ with ⟨an, han, rfl⟩
          rcases Finset.mem_image.mp hadAZ with ⟨bn, hbn, hbnEq⟩
          have hdn_eq : ((dn : ℤ)).toNat = dn := rfl
          have han_eq : ((an : ℤ)).toNat = an := rfl
          have hbn_eq : ((an : ℤ) - (dn : ℤ)).toNat = bn := by rw [← hbnEq]; rfl
          rw [hdn_eq, han_eq, hbn_eq]
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hdn, Finset.mem_product.mpr ⟨hbn, han⟩⟩, ?_⟩
          dsimp only
          omega
        have hcard_fib : ∀ d ∈ Dpos ∩ AZ, (fibers d).card = (AZ.filter (fun a ↦ a - d ∈ AZ)).card := by
          intro d _
          refine Finset.card_image_of_injOn fun a₁ ha₁ a₂ ha₂ hEq ↦ ?_
          have ha1 := (Finset.mem_filter.mp ha₁).1
          have ha2 := (Finset.mem_filter.mp ha₂).1
          rcases Finset.mem_image.mp ha1 with ⟨n₁, _, rfl⟩
          rcases Finset.mem_image.mp ha2 with ⟨n₂, _, rfl⟩
          have h3 : n₁ = n₂ := congrArg (fun p : ℕ × ℕ × ℕ ↦ p.2.2) hEq
          exact congrArg (fun n : ℕ ↦ (n : ℤ)) h3
        calc ∑ d ∈ Dpos ∩ AZ, (AZ.filter (fun a ↦ a - d ∈ AZ)).card
            = ∑ d ∈ Dpos ∩ AZ, (fibers d).card := by
              refine Finset.sum_congr rfl fun d hd ↦ (hcard_fib d hd).symm
          _ = ((Dpos ∩ AZ).biUnion fibers).card := (Finset.card_biUnion hdisj).symm
          _ ≤ (additiveTriples A).card := Finset.card_le_card hsub)
    have hK_mul : K * ((Dpos ∩ AZ).card : ℝ) ≤ ((additiveTriples A).card : ℝ) := by
      calc K * ((Dpos ∩ AZ).card : ℝ)
          = ∑ _d ∈ Dpos ∩ AZ, K := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ d ∈ Dpos ∩ AZ, ((AZ.filter (fun a ↦ a - d ∈ AZ)).card : ℝ) :=
            Finset.sum_le_sum fun d hd ↦ (mem_popDiff_iff.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hd).1).1).2
        _ ≤ ((additiveTriples A).card : ℝ) := hsum_le
    have hKsq : K * (ε ^ ((1 : ℝ) / 2) * N) = ε * (N : ℝ) ^ 2 := by
      dsimp only [K]
      have hsq : ε ^ ((1 : ℝ) / 2) * ε ^ ((1 : ℝ) / 2) = ε := by
        rw [← Real.rpow_add hε]; norm_num
      calc ε ^ ((1 : ℝ) / 2) * (N : ℝ) * (ε ^ ((1 : ℝ) / 2) * (N : ℝ))
          = (ε ^ ((1 : ℝ) / 2) * ε ^ ((1 : ℝ) / 2)) * (N : ℝ) ^ 2 := by ring
        _ = ε * (N : ℝ) ^ 2 := by rw [hsq]
    nlinarith
  -- Every element of `Dpos ∪ AZ` lies in `Icc (1 : ℤ) N`, which has size `N`
  have hunion_sub : Dpos ∪ AZ ⊆ Finset.Icc (1 : ℤ) (N : ℤ) := by
    intro d hd
    rcases Finset.mem_union.mp hd with hD | hAZ
    · rcases Finset.mem_filter.mp hD with ⟨hdD, hdpos⟩
      rcases Finset.mem_sub.mp (mem_popDiff_iff.mp hdD).1 with ⟨a, ha, b, hb, rfl⟩
      rcases Finset.mem_image.mp ha with ⟨an, han, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨bn, hbn, rfl⟩
      have ha1 := Finset.mem_Icc.mp (hA han)
      have hb1 := Finset.mem_Icc.mp (hA hbn)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rcases Finset.mem_image.mp hAZ with ⟨an, han, rfl⟩
      have ha1 := Finset.mem_Icc.mp (hA han)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hunion_card : (Dpos ∪ AZ).card ≤ N := by
    have h := Finset.card_le_card hunion_sub
    have hIcc : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by
      rw [Int.card_Icc]; omega
    omega
  have hIE : Dpos.card + AZ.card = (Dpos ∪ AZ).card + (Dpos ∩ AZ).card :=
    Finset.card_union_add_card_inter Dpos AZ |>.symm
  have hIE_real : (Dpos.card : ℝ) + (A.card : ℝ) ≤ (N : ℝ) + ((Dpos ∩ AZ).card : ℝ) := by
    rw [← toIntFinset_card A]
    have : Dpos.card + AZ.card ≤ N + (Dpos ∩ AZ).card := by omega
    exact_mod_cast this
  have hD_real : (D.card : ℝ) ≤ 2 * (Dpos.card : ℝ) + 1 := by exact_mod_cast hD_le
  linarith

/-- Lemma 9 of Green (2004): almost every `a ∈ A` has almost all differences `a - a'` in
`popDiff A (32 * ε^(1/2) * N)`. -/
lemma lemma9_good_elements {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    {ε : ℝ} (hε : 0 < ε) :
    let AZ := toIntFinset A
    let D := popDiff AZ (32 * ε ^ ((1 : ℝ) / 2) * N)
    let bad := AZ.filter (fun a ↦ 16 * ε ^ ((1 : ℝ) / 4) * N < ((AZ.filter (fun b ↦ a - b ∉ D)).card : ℝ))
    (bad.card : ℝ) ≤ 4 * ε ^ ((1 : ℝ) / 4) * N := by
  intro AZ D bad
  by_cases hN0 : N = 0
  · subst hN0
    have hAe : A = ∅ := Finset.subset_empty.mp (by simpa using hA)
    simp [bad, AZ, toIntFinset, hAe]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  -- Double count pairs `(a, b) ∈ AZ × AZ` with `a - b ∉ D`
  set nonPop := (AZ - AZ) \ D
  have hnonPop_sub : nonPop ⊆ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1) := by
    intro d hd
    rcases Finset.mem_sub.mp (Finset.mem_sdiff.mp hd).1 with ⟨a, ha, b, hb, rfl⟩
    rcases Finset.mem_image.mp ha with ⟨an, han, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨bn, hbn, rfl⟩
    have ha1 := Finset.mem_Icc.mp (hA han)
    have hb1 := Finset.mem_Icc.mp (hA hbn)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hnonPop_card : nonPop.card ≤ 2 * N := by
    have h := Finset.card_le_card hnonPop_sub
    have hIcc : (Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)).card ≤ 2 * N := by
      rw [Int.card_Icc]; omega
    omega
  have hsum_eq : ∑ a ∈ AZ, (AZ.filter (fun b ↦ a - b ∉ D)).card =
      ∑ d ∈ nonPop, (AZ.filter (fun a ↦ a - d ∈ AZ)).card := by
    let pairs := (AZ ×ˢ AZ).filter (fun p ↦ p.1 - p.2 ∉ D)
    have h1 : pairs.card = ∑ a ∈ AZ, (AZ.filter (fun b ↦ a - b ∉ D)).card := by
      have hbi : pairs = AZ.biUnion (fun a ↦ (AZ.filter (fun b ↦ a - b ∉ D)).image (fun b ↦ (a, b))) := by
        ext ⟨a, b⟩
        simp [pairs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, and_assoc]
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun a _ ↦ Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)
      · intro a₁ _ a₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, hEq⟩
        exact hne (Prod.mk.inj hEq).1.symm
    have h2 : pairs.card = ∑ d ∈ nonPop, (AZ.filter (fun a ↦ a - d ∈ AZ)).card := by
      have hbi : pairs = nonPop.biUnion (fun d ↦ (AZ.filter (fun a ↦ a - d ∈ AZ)).image (fun a ↦ (a, a - d))) := by
        ext ⟨a, b⟩
        simp only [pairs, nonPop, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
          Finset.mem_sdiff, Finset.mem_image]
        constructor
        · rintro ⟨⟨ha, hb⟩, hnotD⟩
          refine ⟨a - b, ⟨Finset.sub_mem_sub ha hb, hnotD⟩, a, ⟨ha, by simpa using hb⟩, by simp⟩
        · rintro ⟨d, ⟨_, hnotD⟩, a', ⟨ha', had'⟩, hEq⟩
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact ⟨⟨ha', had'⟩, by simpa using hnotD⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun d _ ↦ Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)
      · intro d₁ _ d₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨a₁, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨a₂, _, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, hsub⟩
        exact hne (sub_right_inj.mp hsub).symm
    rw [← h1, h2]
  have hsum_ub : ∑ a ∈ AZ, ((AZ.filter (fun b ↦ a - b ∉ D)).card : ℝ) ≤
      64 * ε ^ ((1 : ℝ) / 2) * (N : ℝ) ^ 2 := by
    rw [← Nat.cast_sum, hsum_eq, Nat.cast_sum]
    calc ∑ d ∈ nonPop, ((AZ.filter (fun a ↦ a - d ∈ AZ)).card : ℝ)
        ≤ ∑ _d ∈ nonPop, (32 * ε ^ ((1 : ℝ) / 2) * N) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have h1 : d ∈ AZ - AZ := (Finset.mem_sdiff.mp hd).1
          have h2 : d ∉ D := (Finset.mem_sdiff.mp hd).2
          by_contra hgt
          push Not at hgt
          exact h2 (mem_popDiff_iff.mpr ⟨h1, hgt.le⟩)
      _ = (nonPop.card : ℝ) * (32 * ε ^ ((1 : ℝ) / 2) * N) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (N : ℝ)) * (32 * ε ^ ((1 : ℝ) / 2) * N) := by
          gcongr; exact_mod_cast hnonPop_card
      _ = 64 * ε ^ ((1 : ℝ) / 2) * (N : ℝ) ^ 2 := by ring
  have hmarkov : (16 * ε ^ ((1 : ℝ) / 4) * N) * (bad.card : ℝ) ≤
      64 * ε ^ ((1 : ℝ) / 2) * (N : ℝ) ^ 2 := by
    calc (16 * ε ^ ((1 : ℝ) / 4) * N) * (bad.card : ℝ)
        = ∑ _a ∈ bad, (16 * ε ^ ((1 : ℝ) / 4) * N) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ bad, ((AZ.filter (fun b ↦ a - b ∉ D)).card : ℝ) :=
          Finset.sum_le_sum fun a ha ↦ (Finset.mem_filter.mp ha).2.le
      _ ≤ ∑ a ∈ AZ, ((AZ.filter (fun b ↦ a - b ∉ D)).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)
      _ ≤ 64 * ε ^ ((1 : ℝ) / 2) * (N : ℝ) ^ 2 := hsum_ub
  have hsq : ε ^ ((1 : ℝ) / 4) * ε ^ ((1 : ℝ) / 4) = ε ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hε]; norm_num
  have hpos : 0 < 16 * ε ^ ((1 : ℝ) / 4) * N := by positivity
  nlinarith

/-- Lemma 10 of Green (2004) (Lev–Łuczak–Schoen): elementary 15-line inclusion-exclusion proof! -/
lemma lemma10_popular_subset {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) {K M : ℝ} (hK0 : 0 ≤ K) (hM : 0 < M) (hKM : K ≤ 2 * M)
    (hGM : (Fintype.card G : ℝ) * K ≤ M ^ 2)
    (hD : ((popDiff S K).card : ℝ) ≤ 2 * (S.card : ℝ) - 4 * M) :
    ∃ X : Finset G, X ⊆ S ∧ ((S \ X).card : ℝ) ≤ M ∧ X - X ⊆ popDiff S K := by
  set D := popDiff S K
  let badDeg : G → ℕ := fun x ↦ (S.filter (fun s ↦ x - s ∉ D)).card
  let X := S.filter (fun x ↦ (badDeg x : ℝ) ≤ M)
  refine ⟨X, Finset.filter_subset _ _, ?_, ?_⟩
  · -- Bound `|S \ X| ≤ M` by double counting
    have hsum_eq : ∑ x ∈ S, badDeg x =
        ∑ d ∈ (S - S) \ D, (S.filter (fun a ↦ a - d ∈ S)).card := by
      let pairs := (S ×ˢ S).filter (fun p ↦ p.1 - p.2 ∉ D)
      have h1 : pairs.card = ∑ x ∈ S, badDeg x := by
        have hbi : pairs = S.biUnion (fun x ↦ (S.filter (fun s ↦ x - s ∉ D)).image (fun s ↦ (x, s))) := by
          ext ⟨x, s⟩; simp [pairs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, and_assoc]
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun x _ ↦
            Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)
        · intro x₁ _ x₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro p hp1 hp2
          rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨_, _, hEq⟩
          exact hne (Prod.mk.inj hEq).1.symm
      have h2 : pairs.card = ∑ d ∈ (S - S) \ D, (S.filter (fun a ↦ a - d ∈ S)).card := by
        have hbi : pairs = ((S - S) \ D).biUnion
            (fun d ↦ (S.filter (fun a ↦ a - d ∈ S)).image (fun a ↦ (a, a - d))) := by
          ext ⟨a, b⟩
          simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
            Finset.mem_sdiff, Finset.mem_image]
          constructor
          · rintro ⟨⟨ha, hb⟩, hnotD⟩
            refine ⟨a - b, ⟨Finset.sub_mem_sub ha hb, hnotD⟩, a, ⟨ha, by simpa using hb⟩, by simp⟩
          · rintro ⟨d, ⟨_, hnotD⟩, a', ⟨ha', had'⟩, hEq⟩
            rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            exact ⟨⟨ha', had'⟩, by simpa using hnotD⟩
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun d _ ↦
            Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)
        · intro d₁ _ d₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro p hp1 hp2
          rcases Finset.mem_image.mp hp1 with ⟨a₁, _, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨a₂, _, hEq⟩
          rcases Prod.mk.inj hEq with ⟨rfl, hsub⟩
          exact hne (sub_right_inj.mp hsub).symm
      rw [← h1, h2]
    have hsum_le : ∑ x ∈ S, (badDeg x : ℝ) ≤ M ^ 2 := by
      rw [← Nat.cast_sum, hsum_eq, Nat.cast_sum]
      calc ∑ d ∈ (S - S) \ D, ((S.filter (fun a ↦ a - d ∈ S)).card : ℝ)
          ≤ ∑ _d ∈ (S - S) \ D, K := by
            refine Finset.sum_le_sum fun d hd ↦ ?_
            have h1 := (Finset.mem_sdiff.mp hd).1
            have h2 := (Finset.mem_sdiff.mp hd).2
            by_contra hgt; push Not at hgt
            exact h2 (mem_popDiff_iff.mpr ⟨h1, hgt.le⟩)
        _ = (((S - S) \ D).card : ℝ) * K := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card G : ℝ) * K := by
            gcongr; exact_mod_cast Finset.card_le_univ _
        _ ≤ M ^ 2 := hGM
    have hmarkov : M * ((S \ X).card : ℝ) ≤ M ^ 2 := by
      calc M * ((S \ X).card : ℝ)
          = ∑ _x ∈ S \ X, M := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ S \ X, (badDeg x : ℝ) := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            have hxS := (Finset.mem_sdiff.mp hx).1
            have hxnotX := (Finset.mem_sdiff.mp hx).2
            have : ¬ (badDeg x : ℝ) ≤ M := fun h ↦ hxnotX (Finset.mem_filter.mpr ⟨hxS, h⟩)
            linarith
        _ ≤ ∑ x ∈ S, (badDeg x : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ ↦ by positivity)
        _ ≤ M ^ 2 := hsum_le
    nlinarith
  · -- Inclusion-exclusion: for any `x, y ∈ X`, `x - y ∈ D`
    intro z hz
    rcases Finset.mem_sub.mp hz with ⟨x, hx, y, hy, rfl⟩
    have hxS := (Finset.mem_filter.mp hx).1
    have hxM := (Finset.mem_filter.mp hx).2
    have hyS := (Finset.mem_filter.mp hy).1
    have hyM := (Finset.mem_filter.mp hy).2
    let Ux := (S.filter (fun s ↦ x - s ∈ D)).image (fun s ↦ x - s)
    let Uy := (S.filter (fun s ↦ y - s ∈ D)).image (fun s ↦ y - s)
    have hUx_sub : Ux ⊆ D := by
      intro d hd; rcases Finset.mem_image.mp hd with ⟨s, hs, rfl⟩; exact (Finset.mem_filter.mp hs).2
    have hUy_sub : Uy ⊆ D := by
      intro d hd; rcases Finset.mem_image.mp hd with ⟨s, hs, rfl⟩; exact (Finset.mem_filter.mp hs).2
    have hUx_card : (S.card : ℝ) - M ≤ (Ux.card : ℝ) := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ sub_right_inj.mp h)]
      have hpart := Finset.card_filter_add_card_filter_not (s := S) (fun s ↦ x - s ∈ D)
      have hpartR : ((S.filter (fun s ↦ x - s ∈ D)).card : ℝ) + (badDeg x : ℝ) = (S.card : ℝ) := by
        exact_mod_cast hpart
      linarith
    have hUy_card : (S.card : ℝ) - M ≤ (Uy.card : ℝ) := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ sub_right_inj.mp h)]
      have hpart := Finset.card_filter_add_card_filter_not (s := S) (fun s ↦ y - s ∈ D)
      have hpartR : ((S.filter (fun s ↦ y - s ∈ D)).card : ℝ) + (badDeg y : ℝ) = (S.card : ℝ) := by
        exact_mod_cast hpart
      linarith
    have hIE := Finset.card_union_add_card_inter Ux Uy
    have hunion_le : (Ux ∪ Uy).card ≤ D.card := Finset.card_le_card (Finset.union_subset hUx_sub hUy_sub)
    have hinter_ge : 2 * M ≤ ((Ux ∩ Uy).card : ℝ) := by
      have h1 : ((Ux ∪ Uy).card : ℝ) + ((Ux ∩ Uy).card : ℝ) = (Ux.card : ℝ) + (Uy.card : ℝ) := by
        exact_mod_cast hIE
      have h2 : ((Ux ∪ Uy).card : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hunion_le
      linarith
    -- Every `d ∈ Ux ∩ Uy` yields a unique `s₁ = x - d ∈ S` such that `s₁ - (x - y) = y - d ∈ S`
    have hinj_rep : (Ux ∩ Uy).card ≤ (S.filter (fun s₁ ↦ s₁ - (x - y) ∈ S)).card := by
      have hsub_rep : (Ux ∩ Uy).image (fun d ↦ x - d) ⊆ S.filter (fun s₁ ↦ s₁ - (x - y) ∈ S) := by
        intro s₁ hs₁
        rcases Finset.mem_image.mp hs₁ with ⟨d, hd, rfl⟩
        rcases Finset.mem_inter.mp hd with ⟨hd1, hd2⟩
        rcases Finset.mem_image.mp hd1 with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hd2 with ⟨b, hb, hab⟩
        have haS := (Finset.mem_filter.mp ha).1
        have hbS := (Finset.mem_filter.mp hb).1
        rw [Finset.mem_filter]
        refine ⟨by simpa using haS, ?_⟩
        have hEq : x - (x - a) - (x - y) = b := by
          calc x - (x - a) - (x - y) = y - (x - a) := by abel
            _ = y - (y - b) := by rw [← hab]
            _ = b := by abel
        rw [hEq]; exact hbS
      rw [← Finset.card_image_of_injective (Ux ∩ Uy) (fun _ _ h ↦ sub_right_inj.mp h)]
      exact Finset.card_le_card hsub_rep
    refine mem_popDiff_iff.mpr ⟨Finset.sub_mem_sub hxS hyS, ?_⟩
    have hrepR : ((Ux ∩ Uy).card : ℝ) ≤ ((S.filter (fun s₁ ↦ s₁ - (x - y) ∈ S)).card : ℝ) := by
      exact_mod_cast hinj_rep
    linarith

/-- Any subset `E ⊆ {1, ..., K}` of size `≥ 9 * K / 10` contains at least `K^2 / 10`
additive triples (for `K ≥ 100`). -/
lemma dense_subset_many_triples {K : ℕ} (hK : 100 ≤ K) {E : Finset ℕ}
    (hE : E ⊆ Finset.Icc 1 K) (hcard : 9 * K ≤ 10 * E.card) :
    K ^ 2 / 10 ≤ (additiveTriples E).card := by
  let allPairs := (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter (fun p ↦ p.1 + p.2 ≤ K)
  let miss := Finset.Icc 1 K \ E
  have hmiss_card : miss.card = K - E.card := by
    rw [Finset.card_sdiff_of_subset hE, Nat.card_Icc]; omega
  let bad1 := allPairs.filter (fun p ↦ p.1 ∈ miss)
  let bad2 := allPairs.filter (fun p ↦ p.2 ∈ miss)
  let bad3 := allPairs.filter (fun p ↦ p.1 + p.2 ∈ miss)
  let good := allPairs \ (bad1 ∪ bad2 ∪ bad3)
  have hgood_inj : good.card ≤ (additiveTriples E).card := by
    have hsub : good.image (fun p ↦ (p.1, p.2, p.1 + p.2)) ⊆ additiveTriples E := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨⟨a, b⟩, hp, rfl⟩
      rcases Finset.mem_sdiff.mp hp with ⟨hpAll, hpNotBad⟩
      rcases Finset.mem_filter.mp hpAll with ⟨hpProd, hsumK⟩
      rcases Finset.mem_product.mp hpProd with ⟨haI, hbI⟩
      have ha1 := (Finset.mem_Icc.mp haI).1
      have hb1 := (Finset.mem_Icc.mp hbI).1
      have haE : a ∈ E := by
        by_contra h
        exact hpNotBad (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hpAll, Finset.mem_sdiff.mpr ⟨haI, h⟩⟩)))
      have hbE : b ∈ E := by
        by_contra h
        exact hpNotBad (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hpAll, Finset.mem_sdiff.mpr ⟨hbI, h⟩⟩)))
      have habE : a + b ∈ E := by
        by_contra h
        exact hpNotBad (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hpAll, Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hsumK⟩, h⟩⟩))
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haE, Finset.mem_product.mpr ⟨hbE, habE⟩⟩, rfl⟩
    rw [← Finset.card_image_of_injective good (f := fun p : ℕ × ℕ ↦ (p.1, p.2, p.1 + p.2))
      (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)]
    exact Finset.card_le_card hsub
  have hall_card : K * (K - 1) / 2 ≤ allPairs.card := by
    have hbi : allPairs = (Finset.Icc 1 (K - 1)).biUnion
        (fun a ↦ (Finset.Icc 1 (K - a)).image (fun b ↦ (a, b))) := by
      ext ⟨a, b⟩
      simp only [allPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hsum⟩
        exact ⟨a, ⟨ha1, by omega⟩, b, ⟨hb1, by omega⟩, rfl⟩
      · rintro ⟨a', ⟨ha1, ha2⟩, b', ⟨hb1, hb2⟩, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨⟨⟨ha1, by omega⟩, ⟨hb1, by omega⟩⟩, by omega⟩
    rw [hbi, Finset.card_biUnion]
    · have hsum : ∑ a ∈ Finset.Icc 1 (K - 1), ((Finset.Icc 1 (K - a)).image (fun b ↦ (a, b))).card =
          ∑ a ∈ Finset.Icc 1 (K - 1), (K - a) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Nat.card_Icc]
        omega
      rw [hsum]
      have hsum_id : ∑ a ∈ Finset.Icc 1 (K - 1), (K - a) = K * (K - 1) / 2 := by
        have h1 : ∑ a ∈ Finset.Icc 1 (K - 1), (K - a) = ∑ j ∈ Finset.Icc 1 (K - 1), j := by
          refine Finset.sum_bij (fun a _ ↦ K - a) ?_ ?_ ?_ ?_
          · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
          · intro a₁ ha₁ a₂ ha₂ h; rw [Finset.mem_Icc] at ha₁ ha₂; omega
          · intro j hj; rw [Finset.mem_Icc] at hj
            exact ⟨K - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
        have h2 : ∑ j ∈ Finset.Icc 1 (K - 1), j = ∑ j ∈ Finset.range K, j := by
          have hsub : Finset.range K = insert 0 (Finset.Icc 1 (K - 1)) := by
            ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hsub, Finset.sum_insert (by simp), zero_add]
        rw [h1, h2, Finset.sum_range_id]
      omega
    · intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  have hbad1 : bad1.card ≤ miss.card * K := by
    have hsub : bad1 ⊆ miss ×ˢ Finset.Icc 1 K := fun ⟨a, b⟩ hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpAll, haM⟩
      exact Finset.mem_product.mpr ⟨haM, (Finset.mem_product.mp (Finset.mem_filter.mp hpAll).1).2⟩
    calc bad1.card ≤ (miss ×ˢ Finset.Icc 1 K).card := Finset.card_le_card hsub
      _ = miss.card * K := by
          rw [Finset.card_product, Nat.card_Icc, show K + 1 - 1 = K by omega]
  have hbad2 : bad2.card ≤ miss.card * K := by
    have hsub : bad2 ⊆ Finset.Icc 1 K ×ˢ miss := fun ⟨a, b⟩ hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpAll, hbM⟩
      exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hpAll).1).1, hbM⟩
    calc bad2.card ≤ (Finset.Icc 1 K ×ˢ miss).card := Finset.card_le_card hsub
      _ = miss.card * K := by
          rw [Finset.card_product, Nat.card_Icc, show K + 1 - 1 = K by omega, mul_comm]
  have hbad3 : bad3.card ≤ miss.card * K := by
    have hsub : bad3.image (fun p ↦ (p.1 + p.2, p.1)) ⊆ miss ×ˢ Finset.Icc 1 K := fun q hq ↦ by
      rcases Finset.mem_image.mp hq with ⟨⟨a, b⟩, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpAll, hsumM⟩
      exact Finset.mem_product.mpr ⟨hsumM, (Finset.mem_product.mp (Finset.mem_filter.mp hpAll).1).1⟩
    rw [← Finset.card_image_of_injective bad3 (f := fun p : ℕ × ℕ ↦ (p.1 + p.2, p.1))
      (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 (by omega))]
    calc (bad3.image (fun p ↦ (p.1 + p.2, p.1))).card ≤ (miss ×ˢ Finset.Icc 1 K).card :=
          Finset.card_le_card hsub
      _ = miss.card * K := by
          rw [Finset.card_product, Nat.card_Icc, show K + 1 - 1 = K by omega]
  have hgood_ge : allPairs.card ≤ good.card + bad1.card + bad2.card + bad3.card := by
    have h2 : (bad1 ∪ bad2 ∪ bad3).card ≤ bad1.card + bad2.card + bad3.card := by
      calc (bad1 ∪ bad2 ∪ bad3).card ≤ (bad1 ∪ bad2).card + bad3.card := Finset.card_union_le _ _
        _ ≤ bad1.card + bad2.card + bad3.card := by gcongr; exact Finset.card_union_le _ _
    have h3 : allPairs.card ≤ good.card + (bad1 ∪ bad2 ∪ bad3).card := by
      have hsubU : allPairs ⊆ good ∪ (bad1 ∪ bad2 ∪ bad3) := by
        intro x hx; by_cases h : x ∈ bad1 ∪ bad2 ∪ bad3
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
      exact (Finset.card_le_card hsubU).trans (Finset.card_union_le _ _)
    omega
  have hmiss_le : 10 * miss.card ≤ K := by omega
  have hK2 : K * (K - 1) + K = K ^ 2 := by
    cases K with | zero => simp | succ m => simp only [Nat.succ_sub_one, sq]; ring
  have hdiv2 : K * (K - 1) ≤ 2 * (K * (K - 1) / 2) + 1 := by omega
  have hdiv10 : 10 * (K ^ 2 / 10) ≤ K ^ 2 := Nat.mul_div_le (K ^ 2) 10
  nlinarith

/-- Index-2 subgroup lemma for `ZMod t` via Mathlib's `Finset.card_mul_finset_lt_two`:
if `X ⊆ ZMod t` satisfies `t / 3 ≤ |X| ≤ t / 2` and `|X - X| < 2 * |X| - t / 3`,
then `2 ∣ t` and all elements of `X` have the same parity (`x.val % 2`). -/
lemma zmod_small_diff_same_parity {t : ℕ} [NeZero t] (ht : 4 ≤ t)
    {X : Finset (ZMod t)} (hX_lo : (t : ℝ) / 3 ≤ (X.card : ℝ))
    (hX_hi : (X.card : ℝ) ≤ (t : ℝ) / 2)
    (hdiff : ((X - X).card : ℝ) < 2 * (X.card : ℝ) - (t : ℝ) / 3) :
    2 ∣ t ∧ ∃ r : ℕ, r < 2 ∧ ∀ x ∈ X, x.val % 2 = r := by
  classical
  have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hXpos : (0 : ℝ) < X.card := by linarith
  have hXne : X.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hXpos)
  have hXX_ge : X.card ≤ (X - X).card := by
    rcases hXne with ⟨x0, hx0⟩
    have hsub : X.image (· - x0) ⊆ X - X := fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact Finset.sub_mem_sub hx hx0
    rw [← Finset.card_image_of_injective X (fun _ _ h ↦ sub_left_inj.mp h)]
    exact Finset.card_le_card hsub
  have hXX_geR : (X.card : ℝ) ≤ ((X - X).card : ℝ) := by exact_mod_cast hXX_ge
  let ε : ℝ := (2 * (X.card : ℝ) - ((X - X).card : ℝ)) / (X.card : ℝ)
  have hε_gt : (2 : ℝ) / 3 < ε := by
    dsimp only [ε]
    rw [div_lt_div_iff₀ (by norm_num) hXpos]
    linarith
  have hε0 : 0 < ε := by linarith
  have hε1 : ε ≤ 1 := by
    dsimp only [ε]
    rw [div_le_one hXpos]
    linarith
  have h2eps : 2 / ε - 1 < 2 := by
    have : 2 / ε < 3 := by
      rw [div_lt_iff₀ hε0]
      linarith
    linarith
  -- Transfer to `Multiplicative (ZMod t)` to apply `Finset.card_mul_finset_lt_two`
  let S_mul : Finset (Multiplicative (ZMod t)) := X.image Multiplicative.ofAdd
  let A_mul : Finset (Multiplicative (ZMod t)) := (X.image (- ·)).image Multiplicative.ofAdd
  have hSmul_card : S_mul.card = X.card :=
    Finset.card_image_of_injective X Multiplicative.ofAdd.injective
  have hAmul_card : A_mul.card = X.card := by
    rw [Finset.card_image_of_injective _ Multiplicative.ofAdd.injective,
      Finset.card_image_of_injective _ neg_injective]
  have hSmul_ne : S_mul.Nonempty := Finset.card_pos.mp (hSmul_card ▸ Finset.card_pos.mpr hXne)
  have hprod_card : (A_mul * S_mul).card = (X - X).card := by
    have hEq : A_mul * S_mul = (X - X).image Multiplicative.ofAdd := by
      ext z
      simp only [A_mul, S_mul, Finset.mem_mul, Finset.mem_image, Finset.mem_sub]
      constructor
      · rintro ⟨a, ⟨x₁, ⟨u, hu, rfl⟩, rfl⟩, b, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨v - u, ⟨v, hv, u, hu, rfl⟩, by rw [← ofAdd_add, sub_eq_neg_add]⟩
      · rintro ⟨w, ⟨v, hv, u, hu, rfl⟩, rfl⟩
        exact ⟨Multiplicative.ofAdd (-u), ⟨-u, ⟨u, hu, rfl⟩, rfl⟩,
          Multiplicative.ofAdd v, ⟨v, hv, rfl⟩, by rw [← ofAdd_add, sub_eq_neg_add]⟩
    rw [hEq, Finset.card_image_of_injective _ Multiplicative.ofAdd.injective]
  have hmul_le : ((A_mul * S_mul).card : ℝ) ≤ (2 - ε) * (S_mul.card : ℝ) := by
    rw [hprod_card, hSmul_card]
    have hεmul : ε * (X.card : ℝ) = 2 * (X.card : ℝ) - ((X - X).card : ℝ) := by
      dsimp only [ε]; field_simp
    linarith
  obtain ⟨H_mul, _, Z_mul, hH_card, hZ_card, hS_sub⟩ :=
    Finset.card_mul_finset_lt_two hε0 hε1 hSmul_ne ⟨A_mul, by rw [hSmul_card, hAmul_card], hmul_le⟩
  have hZ_le1 : Z_mul.card ≤ 1 := by
    have h1 : (Z_mul.card : ℝ) < 2 := hZ_card.trans_lt h2eps
    have h2 : Z_mul.card < 2 := by exact_mod_cast h1
    omega
  have hZ_ne : Z_mul.Nonempty := by
    rcases hSmul_ne with ⟨s, hs⟩
    have hs' : s ∈ (H_mul : Set (Multiplicative (ZMod t))) * (Z_mul : Set (Multiplicative (ZMod t))) :=
      hS_sub (Finset.mem_coe.mpr hs)
    rcases Set.mem_mul.mp hs' with ⟨_, _, z, hz, _⟩
    exact ⟨z, hz⟩
  obtain ⟨z0, hz0⟩ := Finset.card_eq_one.mp (le_antisymm hZ_le1 (Finset.card_pos.mpr hZ_ne))
  -- Translate `H_mul` back to an `AddSubgroup (ZMod t)`
  let H : AddSubgroup (ZMod t) :=
    { carrier := Multiplicative.toAdd '' (H_mul : Set (Multiplicative (ZMod t)))
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, H_mul.mul_mem ha hb, rfl⟩
      zero_mem' := ⟨1, H_mul.one_mem, rfl⟩
      neg_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨a⁻¹, H_mul.inv_mem ha, rfl⟩ }
  let z : ZMod t := Multiplicative.toAdd z0
  have hX_coset : ∀ x ∈ X, x - z ∈ H := by
    intro x hx
    have hx' : Multiplicative.ofAdd x ∈
        (H_mul : Set (Multiplicative (ZMod t))) * (Z_mul : Set (Multiplicative (ZMod t))) :=
      hS_sub (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
    rcases Set.mem_mul.mp hx' with ⟨h, hh, z', hz', hEq⟩
    have hz'eq : z' = z0 := by
      have : z' ∈ ({z0} : Finset _) := hz0 ▸ hz'
      exact Finset.mem_singleton.mp this
    subst hz'eq
    refine ⟨h, hh, ?_⟩
    have hadd : Multiplicative.toAdd h + z = x := by
      have := congrArg Multiplicative.toAdd hEq
      simpa [z] using this
    exact eq_sub_of_add_eq hadd
  have hH_card_eq : Fintype.card H = Fintype.card H_mul := by
    refine Fintype.card_congr
      { toFun := fun ⟨y, hy⟩ ↦ ⟨Multiplicative.ofAdd y, by
          rcases hy with ⟨a, ha, rfl⟩; exact ha⟩
        invFun := fun ⟨a, ha⟩ ↦ ⟨Multiplicative.toAdd a, ⟨a, ha, rfl⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hH_lt_t : Fintype.card H < t := by
    have h1 : (Fintype.card H : ℝ) < 2 * (X.card : ℝ) := by
      rw [hH_card_eq]
      calc (Fintype.card H_mul : ℝ) ≤ (2 / ε - 1) * (S_mul.card : ℝ) := hH_card
        _ = (2 / ε - 1) * (X.card : ℝ) := by rw [hSmul_card]
        _ < 2 * (X.card : ℝ) := by nlinarith
    have h2 : (Fintype.card H : ℝ) < (t : ℝ) := by linarith
    exact_mod_cast h2
  have hX_le_H : X.card ≤ Fintype.card H := by
    let Hfin : Finset (ZMod t) := Set.toFinset (H : Set (ZMod t))
    have hsub : (X.image (· - z)) ⊆ Hfin := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact Set.mem_toFinset.mpr (hX_coset x hx)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ sub_left_inj.mp h)] at h1
    have h2 : Hfin.card = Fintype.card H := Set.toFinset_card _
    omega
  have hdiv_t : Fintype.card H ∣ t := by
    have hlag := AddSubgroup.card_mul_index H
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card] at hlag
    exact ⟨H.index, hlag.symm⟩
  rcases hdiv_t with ⟨idx, hidx⟩
  have hidx_eq : idx = 2 := by
    have hHpos : 0 < Fintype.card H := Nat.lt_of_lt_of_le (Finset.card_pos.mpr hXne) hX_le_H
    have hidx_ge2 : 2 ≤ idx := by
      by_contra hlt
      have : idx ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with rfl | rfl
      · simp at hidx; omega
      · simp at hidx; omega
    have hidx_lt3 : idx < 3 := by
      have h1 : (t : ℝ) / 3 ≤ (Fintype.card H : ℝ) := hX_lo.trans (by exact_mod_cast hX_le_H)
      have h2 : (t : ℝ) = (Fintype.card H : ℝ) * (idx : ℝ) := by exact_mod_cast hidx
      have : (idx : ℝ) ≤ 3 := by nlinarith
      by_contra hge
      have hge3 : 3 ≤ idx := by omega
      have h3 : (3 : ℝ) ≤ (idx : ℝ) := by exact_mod_cast hge3
      have hEq : (idx : ℝ) = 3 := le_antisymm this h3
      have hcardH_eq : (Fintype.card H : ℝ) = (t : ℝ) / 3 := by nlinarith
      -- Actually `|X| ≤ |H| = t/3` combined with `t/3 ≤ |X|` gives `|X| = t/3`, so `ε = 1`
      -- and `|H| ≤ (2/1 - 1) * |X| = |X|`, AND `|X - X| < 2*|X| - t/3 = |X|` — IMPOSSIBLE since `|X - X| ≥ |X|`!
      have hXX_ge : X.card ≤ (X - X).card := by
        rcases hXne with ⟨x0, hx0⟩
        have hsub : X.image (· - x0) ⊆ X - X := fun y hy ↦ by
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          exact Finset.sub_mem_sub hx hx0
        rw [← Finset.card_image_of_injective X (fun _ _ h ↦ sub_left_inj.mp h)]
        exact Finset.card_le_card hsub
      have hXX_geR : (X.card : ℝ) ≤ ((X - X).card : ℝ) := by exact_mod_cast hXX_ge
      have hXeq : (X.card : ℝ) = (t : ℝ) / 3 := by linarith [show (X.card : ℝ) ≤ (Fintype.card H : ℝ) by exact_mod_cast hX_le_H]
      linarith
    omega
  subst hidx_eq
  refine ⟨⟨Fintype.card H, by omega⟩, z.val % 2, Nat.mod_lt _ (by norm_num), fun x hx ↦ ?_⟩
  -- Every element `h ∈ H` has even `h.val`!
  -- Because `H` has index 2, `2 • y ∈ H` for all `y : ZMod t`, so `E = {y | y.val % 2 = 0} ⊆ H`,
  -- and `|E| = t / 2 = |H|`, hence `H = E`!
  have htwo_mem : ∀ y : ZMod t, y + y ∈ H := by
    intro y
    have hq_card : Fintype.card (ZMod t ⧸ H) = 2 := by
      have hlag := AddSubgroup.card_mul_index H
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card,
        AddSubgroup.index_eq_card, Nat.card_eq_fintype_card] at hlag
      have : Fintype.card H * 2 = Fintype.card H * Fintype.card (ZMod t ⧸ H) := by omega
      exact Nat.eq_of_mul_eq_mul_left (Nat.lt_of_lt_of_le (Finset.card_pos.mpr hXne) hX_le_H) this.symm
    have h2q : (2 : ℕ) • (QuotientAddGroup.mk y : ZMod t ⧸ H) = 0 := by
      rw [← hq_card]
      rcases addOrderOf_dvd_card (x := (QuotientAddGroup.mk y : ZMod t ⧸ H)) with ⟨k, hk⟩
      rw [hk, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
    have hmk : (QuotientAddGroup.mk (y + y) : ZMod t ⧸ H) = 0 := by
      simpa [two_nsmul] using h2q
    exact (QuotientAddGroup.eq_zero_iff (y + y)).mp hmk
  let E : Finset (ZMod t) := Finset.univ.filter (fun y : ZMod t ↦ y.val % 2 = 0)
  let Hfin : Finset (ZMod t) := Set.toFinset (H : Set (ZMod t))
  have hE_sub : E ⊆ Hfin := by
    intro y hy
    have heven : y.val % 2 = 0 := (Finset.mem_filter.mp hy).2
    rw [Set.mem_toFinset]
    have hy_eq : y = ((y.val / 2 : ℕ) : ZMod t) + ((y.val / 2 : ℕ) : ZMod t) := by
      have h1 : (y.val : ZMod t) = y := ZMod.natCast_zmod_val y
      have h2 : y.val = y.val / 2 + y.val / 2 := by omega
      conv_lhs => rw [← h1, h2, Nat.cast_add]
    rw [hy_eq]
    exact htwo_mem _
  have hE_card : E.card = Fintype.card H := by
    have hbij : E.card = (Finset.range (Fintype.card H)).card := by
      refine Finset.card_bij (fun y _ ↦ y.val / 2) ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_range]
        have hlt : y.val < t := ZMod.val_lt y
        omega
      · intro y₁ hy₁ y₂ hy₂ hEq
        have he1 := (Finset.mem_filter.mp hy₁).2
        have he2 := (Finset.mem_filter.mp hy₂).2
        exact ZMod.val_injective t (by omega)
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨((2 * k : ℕ) : ZMod t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [ZMod.val_natCast_of_lt (by omega)]; omega
        · rw [ZMod.val_natCast_of_lt (by omega)]; omega
    rw [hbij, Finset.card_range]
  have hE_eq_H : E = Hfin :=
    Finset.eq_of_subset_of_card_le hE_sub (by rw [hE_card, Set.toFinset_card]; exact le_rfl)
  have hxz_even : (x - z).val % 2 = 0 := by
    have hmem : x - z ∈ E := hE_eq_H ▸ Set.mem_toFinset.mpr (hX_coset x hx)
    exact (Finset.mem_filter.mp hmem).2
  -- Since `2 ∣ t`, `(a + b).val % 2 = (a.val + b.val) % 2` in `ZMod t`
  have hx_eq : x = (x - z) + z := (sub_add_cancel x z).symm
  have hval_add : ((x - z) + z).val = ((x - z).val + z.val) % t := ZMod.val_add (x - z) z
  rw [hx_eq, hval_add]
  have hmod2 : (((x - z).val + z.val) % t) % 2 = ((x - z).val + z.val) % 2 :=
    Nat.mod_mod_of_dvd _ ⟨Fintype.card H, by omega⟩
  rw [hmod2]
  omega

/-- Helper: any finite subset `F ⊆ ℤ` with diameter `< k * t` projecting to a single residue
mod `t` has cardinality at most `k`. -/
lemma zmod_fiber_card_le {t k : ℕ} [NeZero t] (ht : 0 < t)
    {F : Finset ℤ} {r : ZMod t} (hproj : ∀ a ∈ F, (a : ZMod t) = r)
    (hdiam : ∀ a ∈ F, ∀ b ∈ F, a - b < (k : ℤ) * (t : ℤ)) :
    F.card ≤ k := by
  by_cases hne : F.Nonempty
  · let lo := F.min' hne
    have hlo : lo ∈ F := Finset.min'_mem F hne
    have hdiv : ∀ a ∈ F, (t : ℤ) ∣ a - lo := fun a ha ↦
      (ZMod.intCast_eq_intCast_iff_dvd_sub lo a t).mp ((hproj lo hlo).trans (hproj a ha).symm)
    have hsub : F.image (fun a ↦ ((a - lo) / (t : ℤ)).toNat) ⊆ Finset.range k := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨a, ha, rfl⟩
      rw [Finset.mem_range]
      have h1 : lo ≤ a := Finset.min'_le F a ha
      have h2 : a - lo < (k : ℤ) * (t : ℤ) := hdiam a ha lo hlo
      rcases hdiv a ha with ⟨q, hq⟩
      have hqdiv : (a - lo) / (t : ℤ) = q := by rw [hq, Int.mul_ediv_cancel_left _ (by omega)]
      rw [hqdiv]
      have : 0 ≤ q := by nlinarith
      have : q < (k : ℤ) := by nlinarith
      omega
    have hinj : Set.InjOn (fun a ↦ ((a - lo) / (t : ℤ)).toNat) (F : Set ℤ) := by
      intro a₁ ha₁ a₂ ha₂ hEq
      dsimp only at hEq
      rcases hdiv a₁ ha₁ with ⟨q₁, hq₁⟩
      rcases hdiv a₂ ha₂ with ⟨q₂, hq₂⟩
      have h1 : lo ≤ a₁ := Finset.min'_le F a₁ ha₁
      have h2 : lo ≤ a₂ := Finset.min'_le F a₂ ha₂
      have hd1 : (a₁ - lo) / (t : ℤ) = q₁ := by rw [hq₁, Int.mul_ediv_cancel_left _ (by omega)]
      have hd2 : (a₂ - lo) / (t : ℤ) = q₂ := by rw [hq₂, Int.mul_ediv_cancel_left _ (by omega)]
      rw [hd1, hd2] at hEq
      have : 0 ≤ q₁ := by nlinarith
      have : 0 ≤ q₂ := by nlinarith
      have hqeq : q₁ = q₂ := by omega
      subst hqeq
      omega
    calc F.card = (F.image (fun a ↦ ((a - lo) / (t : ℤ)).toNat)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range k).card := Finset.card_le_card hsub
      _ = k := Finset.card_range k
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le k

lemma nat_div50_le_half_sq_div10 {N : ℕ} (hN : 1000 ≤ N) :
    N ^ 2 / 50 ≤ (N / 2) ^ 2 / 10 := by
  have h1 : N ≤ 2 * (N / 2) + 1 := by omega
  have h2 : 500 ≤ N / 2 := by omega
  have h3 : 50 * (N ^ 2 / 50) ≤ N ^ 2 := Nat.mul_div_le (N ^ 2) 50
  have h4 : (N / 2) ^ 2 ≤ 10 * ((N / 2) ^ 2 / 10) + 9 := by omega
  nlinarith

set_option maxHeartbeats 800000 in
/-- Proposition 7 of Green (2004): structural dichotomy for large almost sum-free sets `A ⊆ [1, N]`. -/
theorem proposition7_structure {N : ℕ} (hN : 1000 ≤ N) {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ (1 : ℝ) / 10 ^ 20)
    (hη : η ≤ 1 / 50)
    (hcard : (1 / 2 - η) * (N : ℝ) ≤ (A.card : ℝ))
    (htrip : ((additiveTriples A).card : ℝ) ≤ ε * (N : ℝ) ^ 2) :
    (∃ m M : ℕ, m ≤ M ∧
        ((M - m : ℕ) : ℝ) ≤ (1 / 2 + 3 * η + 60 * ε ^ ((1 : ℝ) / 8)) * (N : ℝ) + 2 ∧
        ((A \ Finset.Icc (m + 1) M).card : ℝ) ≤ 32 * ε ^ ((1 : ℝ) / 8) * (N : ℝ) + 2) ∨
    ((A.filter (fun a ↦ a % 2 = 0)).card : ℝ) ≤ 54 * ε ^ ((1 : ℝ) / 8) * (N : ℝ) + 2 := by
  set δ : ℝ := ε ^ ((1 : ℝ) / 8)
  have hδpos : 0 < δ := Real.rpow_pos_of_pos hε0 _
  have hδ2 : δ ^ 2 = ε ^ ((1 : ℝ) / 4) := by
    dsimp only [δ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]; norm_num
  have hδ4 : δ ^ 4 = ε ^ ((1 : ℝ) / 2) := by
    dsimp only [δ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]; norm_num
  have hδ8 : δ ^ 8 = ε := by
    dsimp only [δ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]; norm_num
  have hδ_le : δ ≤ (1 : ℝ) / 300 := by
    have hpow : ((1 : ℝ) / 300) ^ 8 ≥ (1 : ℝ) / 10 ^ 20 := by norm_num
    by_contra hgt; push Not at hgt
    have : ((1 : ℝ) / 300) ^ 8 < δ ^ 8 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    rw [hδ8] at this
    linarith
  have hδ2_le : δ ^ 2 ≤ δ / 300 := by nlinarith
  have hδ4_le : δ ^ 4 ≤ δ / 300 := by nlinarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNR : (1000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  -- Step 1: Lemma 8 and Lemma 9
  have hL8 := lemma8_popDiff_bound hA hε0 htrip
  have hL9 := lemma9_good_elements hA hε0
  set AZ := toIntFinset A
  set D32 := popDiff AZ (32 * ε ^ ((1 : ℝ) / 2) * N)
  set D1 := popDiff AZ (ε ^ ((1 : ℝ) / 2) * N)
  let GoodZ := AZ.filter (fun a ↦ ((AZ.filter (fun b ↦ a - b ∉ D32)).card : ℝ) ≤ 16 * ε ^ ((1 : ℝ) / 4) * N)
  let Good : Finset ℕ := A.filter (fun a : ℕ ↦ (a : ℤ) ∈ GoodZ)
  have hGood_card : (A.card : ℝ) - 4 * δ ^ 2 * N ≤ (Good.card : ℝ) := by
    have hbij : Good.card = GoodZ.card := by
      refine Finset.card_bij (fun a _ ↦ (a : ℤ))
        (fun a ha ↦ (Finset.mem_filter.mp ha).2)
        (fun _ _ _ _ h ↦ Int.natCast_inj.mp h) ?_
      intro z hz
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hz).1 with ⟨a, ha, rfl⟩
      exact ⟨a, Finset.mem_filter.mpr ⟨ha, hz⟩, rfl⟩
    have hpart := Finset.card_filter_add_card_filter_not (s := AZ)
      (fun a ↦ ((AZ.filter (fun b ↦ a - b ∉ D32)).card : ℝ) ≤ 16 * ε ^ ((1 : ℝ) / 4) * N)
    have hbad_eq : AZ.filter (fun a ↦ ¬ ((AZ.filter (fun b ↦ a - b ∉ D32)).card : ℝ) ≤ 16 * ε ^ ((1 : ℝ) / 4) * N) =
        AZ.filter (fun a ↦ 16 * ε ^ ((1 : ℝ) / 4) * N < ((AZ.filter (fun b ↦ a - b ∉ D32)).card : ℝ)) := by
      ext a; simp only [Finset.mem_filter, not_le]
    rw [hbad_eq] at hpart
    have hpartR : (GoodZ.card : ℝ) +
        ((AZ.filter (fun a ↦ 16 * ε ^ ((1 : ℝ) / 4) * N < ((AZ.filter (fun b ↦ a - b ∉ D32)).card : ℝ))).card : ℝ) =
        (A.card : ℝ) := by
      rw [← toIntFinset_card A]; exact_mod_cast hpart
    rw [hbij, hδ2]
    linarith
  have hGood_ne : Good.Nonempty := by
    refine Finset.card_pos.mp ?_
    have : (0 : ℝ) < (Good.card : ℝ) := by nlinarith
    exact_mod_cast this
  let m := Good.min' hGood_ne
  let M := Good.max' hGood_ne
  have hmG : m ∈ Good := Finset.min'_mem Good hGood_ne
  have hMG : M ∈ Good := Finset.max'_mem Good hGood_ne
  have hm_le_M : m ≤ M := Finset.min'_le Good M hMG
  have hmGoodZ : (m : ℤ) ∈ GoodZ := (Finset.mem_filter.mp hmG).2
  have hMGoodZ : (M : ℤ) ∈ GoodZ := (Finset.mem_filter.mp hMG).2
  -- Every `a ∈ A \ Icc (m + 1) M` is either `m` or outside `Good`
  have hout_card : ((A \ Finset.Icc (m + 1) M).card : ℝ) ≤ 4 * δ ^ 2 * N + 1 := by
    have hsub : A \ Finset.Icc (m + 1) M ⊆ insert m (A \ Good) := by
      intro a ha
      rcases Finset.mem_sdiff.mp ha with ⟨haA, haNotI⟩
      by_cases ham : a = m
      · subst ham; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨haA, fun haG ↦ haNotI ?_⟩)
        have h1 : m ≤ a := Finset.min'_le Good a haG
        have h2 : a ≤ M := Finset.le_max' Good a haG
        exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
    have h1 : (A \ Finset.Icc (m + 1) M).card ≤ (A \ Good).card + 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have h2 : (A \ Good).card + Good.card = A.card := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)]
    have h1R : ((A \ Finset.Icc (m + 1) M).card : ℝ) ≤ ((A \ Good).card : ℝ) + 1 := by exact_mod_cast h1
    have h2R : ((A \ Good).card : ℝ) + (Good.card : ℝ) = (A.card : ℝ) := by exact_mod_cast h2
    linarith
  -- Step 2: Construct `B ⊆ A ∩ Icc (m + 1) M` with `b - m, b - M ∈ D32`
  let B := A.filter (fun b ↦ m < b ∧ b ≤ M ∧ ((b : ℤ) - m) ∈ D32 ∧ ((b : ℤ) - M) ∈ D32)
  have hB_card : (A.card : ℝ) - 36 * δ ^ 2 * N - 1 ≤ (B.card : ℝ) := by
    let badm := AZ.filter (fun a ↦ (m : ℤ) - a ∉ D32)
    let badM := AZ.filter (fun a ↦ (M : ℤ) - a ∉ D32)
    have hbadm_le : (badm.card : ℝ) ≤ 16 * δ ^ 2 * N := by
      rw [hδ2]; exact (Finset.mem_filter.mp hmGoodZ).2
    have hbadM_le : (badM.card : ℝ) ≤ 16 * δ ^ 2 * N := by
      rw [hδ2]; exact (Finset.mem_filter.mp hMGoodZ).2
    have hsub : A \ B ⊆ (A \ Finset.Icc (m + 1) M) ∪
        badm.image Int.toNat ∪ badM.image Int.toNat := by
      intro a ha
      rcases Finset.mem_sdiff.mp ha with ⟨haA, haNotB⟩
      by_cases haI : a ∈ Finset.Icc (m + 1) M
      · have h1 := Finset.mem_Icc.mp haI
        have hnot : ¬ (((a : ℤ) - m) ∈ D32 ∧ ((a : ℤ) - M) ∈ D32) := fun h ↦
          haNotB (Finset.mem_filter.mpr ⟨haA, by omega, h1.2, h.1, h.2⟩)
        rcases not_and_or.mp hnot with hnm | hnM
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          refine Finset.mem_image.mpr ⟨(a : ℤ), Finset.mem_filter.mpr ⟨mem_toIntFinset.mpr haA, ?_⟩, rfl⟩
          intro hmem; apply hnm
          have hneg := neg_mem_popDiff_iff.mpr hmem
          rw [neg_sub] at hneg; exact hneg
        · refine Finset.mem_union_right _ ?_
          refine Finset.mem_image.mpr ⟨(a : ℤ), Finset.mem_filter.mpr ⟨mem_toIntFinset.mpr haA, ?_⟩, rfl⟩
          intro hmem; apply hnM
          have hneg := neg_mem_popDiff_iff.mpr hmem
          rw [neg_sub] at hneg; exact hneg
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨haA, haI⟩))
    have hcard_sdiff : (A \ B).card ≤ (A \ Finset.Icc (m + 1) M).card + badm.card + badM.card := by
      calc (A \ B).card
          ≤ ((A \ Finset.Icc (m + 1) M) ∪ badm.image Int.toNat ∪ badM.image Int.toNat).card :=
            Finset.card_le_card hsub
        _ ≤ ((A \ Finset.Icc (m + 1) M) ∪ badm.image Int.toNat).card + (badM.image Int.toNat).card :=
            Finset.card_union_le _ _
        _ ≤ (A \ Finset.Icc (m + 1) M).card + (badm.image Int.toNat).card + (badM.image Int.toNat).card := by
            gcongr; exact Finset.card_union_le _ _
        _ ≤ (A \ Finset.Icc (m + 1) M).card + badm.card + badM.card := by
            gcongr <;> exact Finset.card_image_le
    have hAB : (A \ B).card + B.card = A.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have h1R : ((A \ B).card : ℝ) ≤ ((A \ Finset.Icc (m + 1) M).card : ℝ) + (badm.card : ℝ) + (badM.card : ℝ) := by
      exact_mod_cast hcard_sdiff
    have h2R : ((A \ B).card : ℝ) + (B.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hAB
    linarith
  -- Step 3: Set `t := M - m`, show `N / 4 < t ≤ N`, project `π : ℤ → ZMod t`
  set t := M - m
  have ht_ge_B : B.card ≤ t := by
    have hsub : B ⊆ Finset.Icc (m + 1) M := fun b hb ↦ by
      have h := (Finset.mem_filter.mp hb).2
      exact Finset.mem_Icc.mpr ⟨by omega, h.2.1⟩
    calc B.card ≤ (Finset.Icc (m + 1) M).card := Finset.card_le_card hsub
      _ = t := by rw [Nat.card_Icc]; omega
  have ht_gt_N4 : (N : ℝ) / 4 < (t : ℝ) := by
    have h1 : (B.card : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge_B
    nlinarith
  have ht_le_N : t ≤ N := by
    have hM_le : M ≤ N := (Finset.mem_Icc.mp (hA (Finset.mem_filter.mp hMG).1)).2
    omega
  have ht_ge4 : 4 ≤ t := by
    have : (250 : ℝ) < (t : ℝ) := by linarith
    have : 250 < t := by exact_mod_cast this
    omega
  have : NeZero t := ⟨by omega⟩
  let proj : ℤ → ZMod t := Int.cast
  let πA : Finset (ZMod t) := AZ.image proj
  let πB : Finset (ZMod t) := (toIntFinset B).image proj
  -- Lemma 11(i): `proj` is injective on `toIntFinset B`, so `|πA| ≥ |πB| = |B|`
  have hπB_inj : Set.InjOn proj (toIntFinset B : Set ℤ) := by
    intro x hx y hy hEq
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    have ha1 := (Finset.mem_filter.mp ha).2
    have hb1 := (Finset.mem_filter.mp hb).2
    have hdvd : (t : ℤ) ∣ (a : ℤ) - (b : ℤ) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub b a t).mp hEq.symm
    rcases hdvd with ⟨k, hk⟩
    have hlo : -((t : ℤ)) < (a : ℤ) - (b : ℤ) := by omega
    have hhi : (a : ℤ) - (b : ℤ) < (t : ℤ) := by omega
    have hk0 : k = 0 := by nlinarith
    subst hk0
    omega
  have hπB_card : πB.card = B.card := by
    rw [Finset.card_image_of_injOn hπB_inj, toIntFinset_card]
  have hπB_sub_πA : πB ⊆ πA :=
    Finset.image_subset_image (Finset.image_subset_image (Finset.filter_subset _ _))
  have hπA_ge_B : B.card ≤ πA.card := hπB_card ▸ Finset.card_le_card hπB_sub_πA
  -- Helper: each fiber of `proj` on `AZ` has size at most `4` (since `t > N / 4`)
  have hfiber_le4 : ∀ r : ZMod t, (AZ.filter (fun a ↦ proj a = r)).card ≤ 4 := by
    intro r
    refine zmod_fiber_card_le (by omega) (fun a ha ↦ (Finset.mem_filter.mp ha).2) (fun a ha b hb ↦ ?_)
    rcases Finset.mem_image.mp (Finset.mem_filter.mp ha).1 with ⟨an, han, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hb).1 with ⟨bn, hbn, rfl⟩
    have h1 := Finset.mem_Icc.mp (hA han)
    have h2 := Finset.mem_Icc.mp (hA hbn)
    have h4t : (N : ℤ) < 4 * (t : ℤ) := by
      have : (N : ℝ) < 4 * (t : ℝ) := by linarith
      exact_mod_cast this
    omega
  -- Lemma 11(ii): `d ∈ D32 → proj d ∈ popDiff πA (8 * ε^(1/2) * N)`
  set Dπ := popDiff πA (8 * ε ^ ((1 : ℝ) / 2) * N)
  have hL11_ii : ∀ d ∈ D32, proj d ∈ Dπ := by
    intro d hd
    rcases mem_popDiff_iff.mp hd with ⟨hdsub, hdrep⟩
    refine mem_popDiff_iff.mpr ⟨?_, ?_⟩
    · rcases Finset.mem_sub.mp hdsub with ⟨a, ha, b, hb, rfl⟩
      rw [show proj (a - b) = proj a - proj b by simp [proj]]
      exact Finset.sub_mem_sub (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb)
    · have hcard_le : (AZ.filter (fun a ↦ a - d ∈ AZ)).card ≤
          4 * (πA.filter (fun r ↦ r - proj d ∈ πA)).card := by
        have hsub : AZ.filter (fun a ↦ a - d ∈ AZ) ⊆
            (πA.filter (fun r ↦ r - proj d ∈ πA)).biUnion (fun r ↦ AZ.filter (fun a ↦ proj a = r)) := by
          intro a ha
          rcases Finset.mem_filter.mp ha with ⟨haAZ, hadAZ⟩
          refine Finset.mem_biUnion.mpr ⟨proj a, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ haAZ, ?_⟩,
            Finset.mem_filter.mpr ⟨haAZ, rfl⟩⟩
          have : proj a - proj d = proj (a - d) := by simp [proj]
          rw [this]
          exact Finset.mem_image_of_mem _ hadAZ
        calc (AZ.filter (fun a ↦ a - d ∈ AZ)).card
            ≤ ((πA.filter (fun r ↦ r - proj d ∈ πA)).biUnion (fun r ↦ AZ.filter (fun a ↦ proj a = r))).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ r ∈ πA.filter (fun r ↦ r - proj d ∈ πA), (AZ.filter (fun a ↦ proj a = r)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _r ∈ πA.filter (fun r ↦ r - proj d ∈ πA), 4 :=
              Finset.sum_le_sum fun r _ ↦ hfiber_le4 r
          _ = 4 * (πA.filter (fun r ↦ r - proj d ∈ πA)).card := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hR : ((AZ.filter (fun a ↦ a - d ∈ AZ)).card : ℝ) ≤
          4 * ((πA.filter (fun r ↦ r - proj d ∈ πA)).card : ℝ) := by exact_mod_cast hcard_le
      linarith
  -- Lemma 11(iii): every `r ∈ Dπ` has at least one preimage in `D1`
  have hL11_iii : ∀ r ∈ Dπ, ∃ d ∈ D1, proj d = r := by
    intro r hr
    rcases mem_popDiff_iff.mp hr with ⟨_, hrrep⟩
    let preim := (Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)).filter (fun d ↦ proj d = r)
    have hpre_card : preim.card ≤ 8 := by
      refine zmod_fiber_card_le (by omega) (fun d hd ↦ (Finset.mem_filter.mp hd).2) (fun a ha b hb ↦ ?_)
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
      have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
      have h8t : 2 * (N : ℤ) < 8 * (t : ℤ) := by
        have : (2 : ℝ) * (N : ℝ) < 8 * (t : ℝ) := by linarith
        exact_mod_cast this
      omega
    -- Map each `u ∈ πA.filter (fun u ↦ u - r ∈ πA)` to a pair `(a_u, a_u - b_u)`
    classical
    let U := πA.filter (fun u ↦ u - r ∈ πA)
    have hchoose : ∀ u ∈ U, ∃ a ∈ AZ, ∃ b ∈ AZ, proj a = u ∧ proj b = u - r := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hu1, hu2⟩
      rcases Finset.mem_image.mp hu1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hu2 with ⟨b, hb, hbEq⟩
      exact ⟨a, ha, b, hb, rfl, hbEq⟩
    have hsum_ge : (U.card : ℝ) ≤ ∑ d ∈ preim, ((AZ.filter (fun a ↦ a - d ∈ AZ)).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast (by
        let fA : ZMod t → ℤ := fun u ↦ if h : u ∈ U then (hchoose u h).choose else 0
        let fB : ZMod t → ℤ := fun u ↦ if h : u ∈ U then (hchoose u h).choose_spec.2.choose else 0
        have hfA : ∀ u (h : u ∈ U), fA u ∈ AZ ∧ proj (fA u) = u := by
          intro u h; simp only [fA, h, ↓reduceDIte]
          exact ⟨(hchoose u h).choose_spec.1, (hchoose u h).choose_spec.2.choose_spec.2.1⟩
        have hfB : ∀ u (h : u ∈ U), fB u ∈ AZ ∧ proj (fB u) = u - r := by
          intro u h; simp only [fB, h, ↓reduceDIte]
          exact ⟨(hchoose u h).choose_spec.2.choose_spec.1, (hchoose u h).choose_spec.2.choose_spec.2.2⟩
        have hU_card_le : U.card ≤ (preim.biUnion (fun d ↦
            (AZ.filter (fun a ↦ a - d ∈ AZ)).image (fun a ↦ (d, a)))).card := by
          have hsub : U.image (fun u ↦ (fA u - fB u, fA u)) ⊆
              preim.biUnion (fun d ↦ (AZ.filter (fun a ↦ a - d ∈ AZ)).image (fun a ↦ (d, a))) := by
            intro p hp
            rcases Finset.mem_image.mp hp with ⟨u, hu, rfl⟩
            have hA1 := hfA u hu
            have hB1 := hfB u hu
            have hd_pre : fA u - fB u ∈ preim := by
              refine Finset.mem_filter.mpr ⟨?_, ?_⟩
              · rcases Finset.mem_image.mp hA1.1 with ⟨an, han, hEqA⟩
                rcases Finset.mem_image.mp hB1.1 with ⟨bn, hbn, hEqB⟩
                have := Finset.mem_Icc.mp (hA han)
                have := Finset.mem_Icc.mp (hA hbn)
                exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              · simp [proj, hA1.2, hB1.2]
            refine Finset.mem_biUnion.mpr ⟨fA u - fB u, hd_pre,
              Finset.mem_image.mpr ⟨fA u, Finset.mem_filter.mpr ⟨hA1.1, by simpa using hB1.1⟩, rfl⟩⟩
          rw [← Finset.card_image_of_injOn (s := U) (f := fun u ↦ (fA u - fB u, fA u))]
          · exact Finset.card_le_card hsub
          · intro u₁ hu₁ u₂ hu₂ hEq
            have h2 : fA u₁ = fA u₂ := (Prod.mk.inj hEq).2
            rw [← (hfA u₁ hu₁).2, ← (hfA u₂ hu₂).2, h2]
        calc U.card ≤ (preim.biUnion (fun d ↦
              (AZ.filter (fun a ↦ a - d ∈ AZ)).image (fun a ↦ (d, a)))).card := hU_card_le
          _ ≤ ∑ d ∈ preim, ((AZ.filter (fun a ↦ a - d ∈ AZ)).image (fun a ↦ (d, a))).card :=
              Finset.card_biUnion_le
          _ = ∑ d ∈ preim, (AZ.filter (fun a ↦ a - d ∈ AZ)).card := by
              refine Finset.sum_congr rfl fun d _ ↦
                Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2))
    have hpre_ne : preim.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hsum_ge
      have : (0 : ℝ) < 8 * ε ^ ((1 : ℝ) / 2) * N := by positivity
      linarith
    obtain ⟨d, hd_pre, hd_max⟩ := Finset.exists_max_image preim
      (fun d ↦ ((AZ.filter (fun a ↦ a - d ∈ AZ)).card : ℝ)) hpre_ne
    have hd_ge : ε ^ ((1 : ℝ) / 2) * N ≤ ((AZ.filter (fun a ↦ a - d ∈ AZ)).card : ℝ) := by
      have h1 : ∑ d' ∈ preim, ((AZ.filter (fun a ↦ a - d' ∈ AZ)).card : ℝ) ≤
          (preim.card : ℝ) * ((AZ.filter (fun a ↦ a - d ∈ AZ)).card : ℝ) := by
        calc ∑ d' ∈ preim, ((AZ.filter (fun a ↦ a - d' ∈ AZ)).card : ℝ)
            ≤ ∑ _d' ∈ preim, ((AZ.filter (fun a ↦ a - d ∈ AZ)).card : ℝ) :=
              Finset.sum_le_sum fun d' hd' ↦ hd_max d' hd'
          _ = (preim.card : ℝ) * ((AZ.filter (fun a ↦ a - d ∈ AZ)).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hpreR : (preim.card : ℝ) ≤ 8 := by exact_mod_cast hpre_card
      have hpos : (0 : ℝ) ≤ ((AZ.filter (fun a ↦ a - d ∈ AZ)).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hd_in_sub : d ∈ AZ - AZ := by
      have hpos : 0 < (AZ.filter (fun a ↦ a - d ∈ AZ)).card := by
        have : (0 : ℝ) < ((AZ.filter (fun a ↦ a - d ∈ AZ)).card : ℝ) := by linarith [show (0 : ℝ) < ε ^ ((1 : ℝ) / 2) * N by positivity]
        exact_mod_cast this
      rcases Finset.card_pos.mp hpos with ⟨a, ha⟩
      rcases Finset.mem_filter.mp ha with ⟨haAZ, hadAZ⟩
      exact Finset.mem_sub.mpr ⟨a, haAZ, a - d, hadAZ, by abel⟩
    exact ⟨d, mem_popDiff_iff.mpr ⟨hd_in_sub, hd_ge⟩, (Finset.mem_filter.mp hd_pre).2⟩
  -- Equation (15): `|D1| ≥ |Dπ| + |B|`
  have h15 : Dπ.card + B.card ≤ D1.card := by
    let R_B := B.image (fun b : ℕ ↦ proj ((b : ℤ) - m))
    have hRB_sub : R_B ⊆ Dπ := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨b, hb, rfl⟩
      exact hL11_ii _ (Finset.mem_filter.mp hb).2.2.2.1
    have hRB_card : R_B.card = B.card := by
      refine Finset.card_image_of_injOn fun b₁ hb₁ b₂ hb₂ hEq ↦ ?_
      have h1 : proj (b₁ : ℤ) = proj (b₂ : ℤ) := by
        have : proj (b₁ : ℤ) - proj (m : ℤ) = proj (b₂ : ℤ) - proj (m : ℤ) := by simpa [proj] using hEq
        exact sub_left_inj.mp this
      have := hπB_inj (mem_toIntFinset.mpr hb₁) (mem_toIntFinset.mpr hb₂) h1
      exact Int.natCast_inj.mp this
    have hfib_sum : ∑ r ∈ Dπ, (D1.filter (fun d ↦ proj d = r)).card ≤ D1.card := by
      have hdisj : (Dπ : Set (ZMod t)).PairwiseDisjoint (fun r ↦ D1.filter (fun d ↦ proj d = r)) := by
        intro r₁ _ r₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro d h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun r _ ↦ Finset.filter_subset _ _)
    have hfib_lb : Dπ.card + R_B.card ≤ ∑ r ∈ Dπ, (D1.filter (fun d ↦ proj d = r)).card := by
      rw [← Finset.sum_sdiff hRB_sub]
      have h1 : ∑ r ∈ Dπ \ R_B, 1 ≤ ∑ r ∈ Dπ \ R_B, (D1.filter (fun d ↦ proj d = r)).card := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        obtain ⟨d, hd1, hdr⟩ := hL11_iii r (Finset.mem_sdiff.mp hr).1
        exact Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨hd1, hdr⟩⟩
      have h2 : ∑ r ∈ R_B, 2 ≤ ∑ r ∈ R_B, (D1.filter (fun d ↦ proj d = r)).card := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        rcases Finset.mem_image.mp hr with ⟨b, hb, rfl⟩
        have hbD1 : ((b : ℤ) - m) ∈ D1 :=
          popDiff_anti AZ (by linarith [show (0 : ℝ) ≤ ε ^ ((1 : ℝ) / 2) * N by positivity])
            (Finset.mem_filter.mp hb).2.2.2.1
        have hbD2 : ((b : ℤ) - M) ∈ D1 :=
          popDiff_anti AZ (by linarith [show (0 : ℝ) ≤ ε ^ ((1 : ℝ) / 2) * N by positivity])
            (Finset.mem_filter.mp hb).2.2.2.2
        have hπ_eq : proj ((b : ℤ) - M) = proj ((b : ℤ) - m) := by
          rw [show (b : ℤ) - M = ((b : ℤ) - m) - (t : ℤ) by omega]
          simp [proj]
        have hne_d : ((b : ℤ) - m) ≠ ((b : ℤ) - M) := by omega
        have hsub2 : {((b : ℤ) - m), ((b : ℤ) - M)} ⊆ D1.filter (fun d ↦ proj d = proj ((b : ℤ) - m)) := by
          intro d hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hbD1, rfl⟩
          · exact Finset.mem_filter.mpr ⟨hbD2, hπ_eq⟩
        calc 2 = ({((b : ℤ) - m), ((b : ℤ) - M)} : Finset ℤ).card := (Finset.card_pair hne_d).symm
          _ ≤ (D1.filter (fun d ↦ proj d = proj ((b : ℤ) - m))).card := Finset.card_le_card hsub2
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
      simp only [Finset.sum_const, smul_eq_mul] at h2
      have hsd := Finset.card_sdiff_add_card_eq_card hRB_sub
      omega
    omega
  have hδN : δ * (N : ℝ) ≤ (N : ℝ) / 300 := by nlinarith [hδ_le, hNpos]
  have hδ2N : δ ^ 2 * (N : ℝ) ≤ δ * (N : ℝ) / 300 := by nlinarith [hδ2_le, hNpos]
  have hδ4N : δ ^ 4 * (N : ℝ) ≤ δ * (N : ℝ) / 300 := by nlinarith [hδ4_le, hNpos]
  have hηN : η * (N : ℝ) ≤ (N : ℝ) / 50 := by nlinarith [hη, hNpos]
  -- Equation (16): `|Dπ| ≤ 2 * N + 40 * δ^2 * N + 2 - 3 * |A|`
  have h16 : (Dπ.card : ℝ) ≤ 2 * (N : ℝ) + 40 * δ ^ 2 * (N : ℝ) + 2 - 3 * (A.card : ℝ) := by
    have h15R : (Dπ.card : ℝ) + (B.card : ℝ) ≤ (D1.card : ℝ) := by exact_mod_cast h15
    rw [← hδ4] at hL8
    have hL8' : (1 / 2 : ℝ) * (D1.card : ℝ) + (A.card : ℝ) ≤ (N : ℝ) + δ ^ 4 * (N : ℝ) + 1 / 2 := by
      have hexp : (N : ℝ) * (1 + δ ^ 4) = (N : ℝ) + δ ^ 4 * (N : ℝ) := by ring
      linarith [hL8, hexp]
    have hδ4_le_δ2 : δ ^ 4 * (N : ℝ) ≤ δ ^ 2 * (N : ℝ) := by
      have : δ ^ 4 ≤ δ ^ 2 := by nlinarith [hδ_le, hδpos, sq_nonneg δ]
      nlinarith [hNpos]
    have hδ2N_nn : (0 : ℝ) ≤ δ ^ 2 * (N : ℝ) := by positivity
    linarith [hL8', h15R, hB_card, hδ4_le_δ2, hδ2N_nn]
  -- Step 4: Apply Lemma 10 to `S = πA ⊆ ZMod t` with `K = 8 * δ^4 * N` and `M = 4 * δ^2 * N`
  have hDπ_le : (Dπ.card : ℝ) ≤ 2 * (πA.card : ℝ) - 4 * (4 * δ ^ 2 * N) := by
    have hπAR : (B.card : ℝ) ≤ (πA.card : ℝ) := by exact_mod_cast hπA_ge_B
    linarith [h16, hB_card, hπAR, hcard, hηN, hδ2N, hδN, hNR]
  have hGM : (Fintype.card (ZMod t) : ℝ) * (8 * ε ^ ((1 : ℝ) / 2) * N) ≤ (4 * δ ^ 2 * N) ^ 2 := by
    rw [ZMod.card, ← hδ4]
    have htR : (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast ht_le_N
    have h1 : (t : ℝ) * (8 * δ ^ 4 * (N : ℝ)) ≤ (N : ℝ) * (8 * δ ^ 4 * (N : ℝ)) := by
      gcongr
    have h2 : (N : ℝ) * (8 * δ ^ 4 * (N : ℝ)) ≤ (4 * δ ^ 2 * (N : ℝ)) ^ 2 := by
      have : (4 * δ ^ 2 * (N : ℝ)) ^ 2 - (N : ℝ) * (8 * δ ^ 4 * (N : ℝ)) = 8 * (δ ^ 2 * (N : ℝ)) ^ 2 := by ring
      nlinarith [sq_nonneg (δ ^ 2 * (N : ℝ))]
    linarith
  have hKM : 8 * ε ^ ((1 : ℝ) / 2) * N ≤ 2 * (4 * δ ^ 2 * N) := by
    rw [← hδ4]
    have : δ ^ 4 ≤ δ ^ 2 := by nlinarith [hδ_le, hδpos, sq_nonneg δ]
    nlinarith [hNpos]
  obtain ⟨X, hX_sub, hX_sdiff, hXX_sub⟩ :=
    lemma10_popular_subset πA (by positivity) (show (0 : ℝ) < 4 * δ ^ 2 * N by positivity) hKM hGM hDπ_le
  have hX_ge : (A.card : ℝ) - 40 * δ ^ 2 * N - 1 ≤ (X.card : ℝ) := by
    have h1 : (πA \ X).card + X.card = πA.card := Finset.card_sdiff_add_card_eq_card hX_sub
    have h1R : ((πA \ X).card : ℝ) + (X.card : ℝ) = (πA.card : ℝ) := by exact_mod_cast h1
    have h2R : (B.card : ℝ) ≤ (πA.card : ℝ) := by exact_mod_cast hπA_ge_B
    linarith
  -- Step 5: Three cases!
  by_cases hCase1 : (t : ℝ) / 2 < (X.card : ℝ)
  · -- Case 1: `|X| > t / 2`, so `X - X = univ` (by pigeonhole in `ZMod t`), hence `t ≤ |Dπ|`!
    have hXX_univ : X - X = Finset.univ := by
      ext d
      simp only [Finset.mem_univ, iff_true]
      let Xd := X.image (fun y ↦ y + d)
      have hXd_card : Xd.card = X.card :=
        Finset.card_image_of_injective X (fun _ _ h ↦ add_right_cancel h)
      have hnot_disj : ¬ Disjoint X Xd := by
        intro hdisj
        have h1 := Finset.card_union_of_disjoint hdisj
        have h2 : (X ∪ Xd).card ≤ t := by
          simpa [ZMod.card] using Finset.card_le_univ (X ∪ Xd)
        have h3 : 2 * X.card ≤ t := by omega
        have h3R : 2 * (X.card : ℝ) ≤ (t : ℝ) := by exact_mod_cast h3
        linarith
      rw [Finset.not_disjoint_iff] at hnot_disj
      rcases hnot_disj with ⟨x, hxX, hxXd⟩
      rcases Finset.mem_image.mp hxXd with ⟨y, hyX, hEq⟩
      exact Finset.mem_sub.mpr ⟨x, hxX, y, hyX, by rw [← hEq]; abel⟩
    left
    refine ⟨m, M, hm_le_M, ?_, ?_⟩
    · have ht_le_D : (t : ℝ) ≤ (Dπ.card : ℝ) := by
        have h1 := Finset.card_le_card hXX_sub
        rw [hXX_univ, Finset.card_univ, ZMod.card] at h1
        exact_mod_cast h1
      change (t : ℝ) ≤ (1 / 2 + 3 * η + 60 * δ) * (N : ℝ) + 2
      linarith [ht_le_D, h16, hcard, hδ2N]
    · linarith [hout_card, hδ2N]
  · push Not at hCase1
    by_cases hCase2 : 2 * (X.card : ℝ) - (t : ℝ) / 3 ≤ ((X - X).card : ℝ)
    · exfalso
      have h1 : ((X - X).card : ℝ) ≤ (Dπ.card : ℝ) := by exact_mod_cast Finset.card_le_card hXX_sub
      have htR : (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast ht_le_N
      linarith [hCase2, h1, h16, hX_ge, hcard, htR, hηN, hδ2N, hδN, hNR]
    · push Not at hCase2
      have hX_lo : (t : ℝ) / 3 ≤ (X.card : ℝ) := by
        have htR : (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast ht_le_N
        linarith [hX_ge, hcard, htR, hηN, hδ2N, hδN, hNR]
      obtain ⟨h2t, r, hr2, hX_par⟩ := zmod_small_diff_same_parity ht_ge4 hX_lo hCase1 hCase2
      -- Count elements of `A` whose parity differs from `r`
      have hdiff_par_le : ((A.filter (fun a ↦ a % 2 ≠ r)).card : ℝ) ≤ 40 * δ ^ 2 * N + 1 := by
        have hsub : A.filter (fun a ↦ a % 2 ≠ r) ⊆
            (A \ B) ∪ B.filter (fun b : ℕ ↦ proj (b : ℤ) ∉ X) := by
          intro a ha
          rcases Finset.mem_filter.mp ha with ⟨haA, hpar⟩
          by_cases haB : a ∈ B
          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haB, fun hmemX ↦ hpar ?_⟩)
            have hval := hX_par (proj (a : ℤ)) hmemX
            have hmod : (proj (a : ℤ)).val % 2 = a % 2 := by
              simp only [proj, Int.cast_natCast, ZMod.val_natCast]
              exact Nat.mod_mod_of_dvd a h2t
            exact hmod.symm.trans hval
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨haA, haB⟩)
        have hBbad_le : (B.filter (fun b : ℕ ↦ proj (b : ℤ) ∉ X)).card ≤ (πA \ X).card := by
          have himg : (B.filter (fun b : ℕ ↦ proj (b : ℤ) ∉ X)).image (fun b : ℕ ↦ proj (b : ℤ)) ⊆ πA \ X := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
            rcases Finset.mem_filter.mp hb with ⟨hbB, hbnotX⟩
            exact Finset.mem_sdiff.mpr ⟨hπB_sub_πA (Finset.mem_image_of_mem _ (mem_toIntFinset.mpr hbB)), hbnotX⟩
          rw [← Finset.card_image_of_injOn (s := B.filter (fun b : ℕ ↦ proj (b : ℤ) ∉ X))
            (f := fun b : ℕ ↦ proj (b : ℤ))]
          · exact Finset.card_le_card himg
          · intro b₁ hb₁ b₂ hb₂ hEq
            exact Int.natCast_inj.mp (hπB_inj (mem_toIntFinset.mpr (Finset.mem_filter.mp hb₁).1)
              (mem_toIntFinset.mpr (Finset.mem_filter.mp hb₂).1) hEq)
        have hcard_le : (A.filter (fun a ↦ a % 2 ≠ r)).card ≤ (A \ B).card + (πA \ X).card :=
          (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hBbad_le _))
        have hAB : (A \ B).card + B.card = A.card :=
          Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
        have h1R : ((A.filter (fun a ↦ a % 2 ≠ r)).card : ℝ) ≤ ((A \ B).card : ℝ) + ((πA \ X).card : ℝ) := by
          exact_mod_cast hcard_le
        have h2R : ((A \ B).card : ℝ) + (B.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hAB
        linarith
      -- Distinguish `r = 0` (impossible by `dense_subset_many_triples`) vs `r = 1` (gives alternative 2!)
      have hr_cases : r = 0 ∨ r = 1 := by omega
      rcases hr_cases with rfl | rfl
      · -- `r = 0`: almost all elements of `A` are even → divide by 2 → contradicts `htrip`!
        exfalso
        let Aeven := A.filter (fun a ↦ a % 2 = 0)
        have hAeven_card : (A.card : ℝ) - (40 * δ ^ 2 * N + 1) ≤ (Aeven.card : ℝ) := by
          have hpart := Finset.card_filter_add_card_filter_not (s := A) (fun a ↦ a % 2 = 0)
          have hR : (Aeven.card : ℝ) + ((A.filter (fun a ↦ a % 2 ≠ 0)).card : ℝ) = (A.card : ℝ) := by
            exact_mod_cast hpart
          linarith
        let E := Aeven.image (· / 2)
        have hE_card : E.card = Aeven.card := by
          refine Finset.card_image_of_injOn fun a₁ ha₁ a₂ ha₂ hEq ↦ ?_
          have h1 := (Finset.mem_filter.mp ha₁).2
          have h2 := (Finset.mem_filter.mp ha₂).2
          omega
        have hE_sub : E ⊆ Finset.Icc 1 (N / 2) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
          have ha1 := Finset.mem_Icc.mp (hA (Finset.mem_filter.mp ha).1)
          have ha2 := (Finset.mem_filter.mp ha).2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hE_dense : 9 * (N / 2) ≤ 10 * E.card := by
          have h1 : (9 : ℝ) * ((N / 2 : ℕ) : ℝ) ≤ 10 * (E.card : ℝ) := by
            rw [hE_card]
            have hhalf : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
              have : 2 * (N / 2) ≤ N := by omega
              have : 2 * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
              linarith
            have hcard' : (N : ℝ) / 2 - η * (N : ℝ) ≤ (A.card : ℝ) := by
              linarith [hcard, show (1 / 2 - η) * (N : ℝ) = (N : ℝ) / 2 - η * (N : ℝ) by ring]
            linarith only [hAeven_card, hcard', hηN, hδ2N, hδN, hNR, hhalf]
          exact_mod_cast h1
        have hEtrip := dense_subset_many_triples (by omega : 100 ≤ N / 2) hE_sub hE_dense
        have hAtrip_ge : (additiveTriples E).card ≤ (additiveTriples A).card := by
          have himg : (additiveTriples E).image (fun t ↦ (2 * t.1, 2 * t.2.1, 2 * t.2.2)) ⊆
              additiveTriples A := by
            intro q hq
            rcases Finset.mem_image.mp hq with ⟨⟨x, y, z⟩, ht, rfl⟩
            rcases Finset.mem_filter.mp ht with ⟨hprod, hsum⟩
            rcases Finset.mem_product.mp hprod with ⟨hxE, hyzE⟩
            rcases Finset.mem_product.mp hyzE with ⟨hyE, hzE⟩
            have h2mem : ∀ u ∈ E, 2 * u ∈ A := fun u hu ↦ by
              rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
              have ha2 := (Finset.mem_filter.mp ha).2
              have : 2 * (a / 2) = a := by omega
              rw [this]; exact (Finset.mem_filter.mp ha).1
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2mem x hxE,
              Finset.mem_product.mpr ⟨h2mem y hyE, h2mem z hzE⟩⟩, by dsimp only at hsum ⊢; omega⟩
          rw [← Finset.card_image_of_injective (additiveTriples E)
            (f := fun t : ℕ × ℕ × ℕ ↦ (2 * t.1, 2 * t.2.1, 2 * t.2.2))
            (fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h ↦ by
              dsimp only at h
              simp only [Prod.mk.injEq] at h
              have h1 : a₁ = a₂ := by omega
              have h2 : b₁ = b₂ := by omega
              have h3 : c₁ = c₂ := by omega
              subst h1; subst h2; subst h3; rfl)]
          exact Finset.card_le_card himg
        have hlow : (N : ℝ) ^ 2 / 50 - 1 ≤ ((additiveTriples A).card : ℝ) := by
          have hnat : N ^ 2 / 50 ≤ (N / 2) ^ 2 / 10 := nat_div50_le_half_sq_div10 hN
          have htr : N ^ 2 / 50 ≤ (additiveTriples A).card := hnat.trans (hEtrip.trans hAtrip_ge)
          have hdiv : (N : ℝ) ^ 2 / 50 - 1 ≤ ((N ^ 2 / 50 : ℕ) : ℝ) := by
            have : N ^ 2 ≤ 50 * (N ^ 2 / 50) + 49 := by omega
            have : (N : ℝ) ^ 2 ≤ 50 * ((N ^ 2 / 50 : ℕ) : ℝ) + 49 := by exact_mod_cast this
            linarith
          have hleR : ((N ^ 2 / 50 : ℕ) : ℝ) ≤ ((additiveTriples A).card : ℝ) := by exact_mod_cast htr
          linarith only [hdiv, hleR]
        have hεN2 : ε * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 / 100 := by
          have h100 : ε ≤ (1 : ℝ) / 100 := by linarith only [hε1]
          have h1 := mul_le_mul_of_nonneg_right h100 (sq_nonneg (N : ℝ))
          linarith only [h1]
        have hN2ge : (1000 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
          have h1 : (1000 : ℝ) * 1000 ≤ (N : ℝ) * (N : ℝ) :=
            mul_le_mul hNR hNR (by norm_num) (by positivity)
          have h2 : (N : ℝ) ^ 2 = (N : ℝ) * (N : ℝ) := sq (N : ℝ)
          linarith only [h1, h2]
        linarith only [hlow, htrip, hεN2, hN2ge]
      · -- `r = 1`: at most `40 * δ^2 * N + 1 ≤ 54 * δ * N + 2` elements of `A` are even!
        right
        have heven_eq : A.filter (fun a ↦ a % 2 = 0) = A.filter (fun a ↦ a % 2 ≠ 1) := by
          ext a; simp only [Finset.mem_filter]; constructor <;> rintro ⟨ha, h⟩ <;> exact ⟨ha, by omega⟩
        rw [heven_eq]
        change ((A.filter (fun a ↦ a % 2 ≠ 1)).card : ℝ) ≤ 54 * δ * (N : ℝ) + 2
        linarith [hdiff_par_le, hδ2N]

end JSP000616
