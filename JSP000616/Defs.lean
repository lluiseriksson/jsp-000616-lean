import Mathlib

open Filter Real Finset

namespace JSP000616

/-- A set of natural numbers is sum-free if it contains no solution to `a + b = c`
(allowing `a = b`). This matches the definition of `IsSumFree` in Erdős Problem #748. -/
def IsSumFree (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a + b ∉ A

/-- Decidable finite-set version of sum-freeness. -/
def IsSumFreeFinset (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a + b ∉ A

instance (A : Finset ℕ) : Decidable (IsSumFreeFinset A) := by
  unfold IsSumFreeFinset
  infer_instance

lemma isSumFree_coe_iff (A : Finset ℕ) : IsSumFree (A : Set ℕ) ↔ IsSumFreeFinset A := by
  simp [IsSumFree, IsSumFreeFinset]

/-- The finset of all sum-free subsets of `{1, ..., n}`. -/
def sumFreeSets (n : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc 1 n).powerset.filter IsSumFreeFinset

/-- `f n` counts the number of sum-free subsets `A ⊆ {1, ..., n}`. -/
def f (n : ℕ) : ℕ :=
  (sumFreeSets n).card

open scoped Classical in
lemma f_eq_set_def (n : ℕ) :
    f n = ((Finset.Icc 1 n).powerset.filter fun A : Finset ℕ ↦ IsSumFree (A : Set ℕ)).card := by
  unfold f sumFreeSets
  congr 1
  ext A
  simp [isSumFree_coe_iff]

/-- Every subset of `(n/2, n]` is sum-free. -/
lemma upperHalf_subset_sumFreeSets (n : ℕ) :
    (Finset.Ioc (n / 2) n).powerset ⊆ sumFreeSets n := by
  intro A hA
  rw [Finset.mem_powerset] at hA
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun a ha ↦ ?_, fun a ha b hb hab ↦ ?_⟩
  · have h1 := Finset.mem_Ioc.mp (hA ha)
    exact Finset.mem_Icc.mpr ⟨by omega, h1.2⟩
  · have h1 := Finset.mem_Ioc.mp (hA ha)
    have h2 := Finset.mem_Ioc.mp (hA hb)
    have h3 := Finset.mem_Ioc.mp (hA hab)
    omega

/-- Every subset of the odd integers in `{1, ..., n}` is sum-free. -/
def oddInterval (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun x ↦ x % 2 = 1)

lemma oddInterval_card (n : ℕ) : (oddInterval n).card = (n + 1) / 2 := by
  induction n with
  | zero => simp [oddInterval]
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    unfold oddInterval at ih ⊢
    rw [hIcc, Finset.filter_insert]
    split_ifs with hodd
    · rw [Finset.card_insert_of_notMem (fun h ↦ hnot (Finset.mem_filter.mp h).1), ih]
      omega
    · rw [ih]
      omega

lemma odd_subset_sumFreeSets (n : ℕ) :
    (oddInterval n).powerset ⊆ sumFreeSets n := by
  intro A hA
  rw [Finset.mem_powerset] at hA
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun a ha ↦ (Finset.mem_filter.mp (hA ha)).1,
    fun a ha b hb hab ↦ ?_⟩
  have h1 := (Finset.mem_filter.mp (hA ha)).2
  have h2 := (Finset.mem_filter.mp (hA hb)).2
  have h3 := (Finset.mem_filter.mp (hA hab)).2
  omega

/-- Trivial lower bound: `2 ^ (n / 2) ≤ f n` for every `n : ℕ`. -/
theorem erdos_748_lower_bound (n : ℕ) : (2 : ℝ) ^ ((n : ℝ) / 2) ≤ (f n : ℝ) := by
  have hcard : 2 ^ (n - n / 2) ≤ f n := by
    have h := Finset.card_le_card (upperHalf_subset_sumFreeSets n)
    rw [Finset.card_powerset, Nat.card_Ioc] at h
    exact h
  have hexp : (n : ℝ) / 2 ≤ ((n - n / 2 : ℕ) : ℝ) := by
    have h : n ≤ 2 * (n - n / 2) := by omega
    have h' : (n : ℝ) ≤ 2 * ((n - n / 2 : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  calc (2 : ℝ) ^ ((n : ℝ) / 2)
      ≤ (2 : ℝ) ^ ((n - n / 2 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ = ((2 ^ (n - n / 2) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
    _ ≤ (f n : ℝ) := by exact_mod_cast hcard

/-- Number of additive triples `(a, b, c) ∈ A³` with `a + b = c`. -/
def additiveTriples (A : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (A ×ˢ (A ×ˢ A)).filter (fun t ↦ t.1 + t.2.1 = t.2.2)

lemma additiveTriples_card_eq_zero_of_sumFree {A : Finset ℕ} (hA : IsSumFreeFinset A) :
    (additiveTriples A).card = 0 := by
  unfold additiveTriples
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht
  simp only [Finset.mem_product] at ht
  intro heq
  exact hA t.1 ht.1 t.2.1 ht.2.1 (heq ▸ ht.2.2)

/-- Disjoint-pairs counting lemma: if `P` is a finset of pairwise disjoint 2-element subsets
of `U`, then the number of subsets `A ⊆ U` containing no element of `P` as a subset is
`3 ^ P.card * 2 ^ (U.card - 2 * P.card)`. -/
lemma card_subsets_avoiding_disjoint_pairs {α : Type*} [DecidableEq α]
    (U : Finset α) (P : Finset (Finset α))
    (hP_sub : ∀ e ∈ P, e ⊆ U)
    (hP_card : ∀ e ∈ P, e.card = 2)
    (hP_disj : (P : Set (Finset α)).PairwiseDisjoint id) :
    (U.powerset.filter fun A ↦ ∀ e ∈ P, ¬ e ⊆ A).card =
      3 ^ P.card * 2 ^ (U.card - 2 * P.card) := by
  induction P using Finset.induction_on generalizing U with
  | empty =>
    simp
  | @insert e P heP ih =>
    have he_sub : e ⊆ U := hP_sub e (Finset.mem_insert_self e P)
    have he_card : e.card = 2 := hP_card e (Finset.mem_insert_self e P)
    have hP_sub' : ∀ e' ∈ P, e' ⊆ U \ e := by
      intro e' he'
      rw [Finset.subset_sdiff]
      refine ⟨hP_sub e' (Finset.mem_insert_of_mem he'), ?_⟩
      exact hP_disj (Finset.mem_insert_of_mem he') (Finset.mem_insert_self e P)
        (fun h ↦ heP (h ▸ he'))
    have hP_card' : ∀ e' ∈ P, e'.card = 2 := fun e' he' ↦ hP_card e' (Finset.mem_insert_of_mem he')
    have hP_disj' : (P : Set (Finset α)).PairwiseDisjoint id :=
      hP_disj.subset (by simp)
    let validE := e.powerset.filter (fun B ↦ B ≠ e)
    let validRest := (U \ e).powerset.filter (fun C ↦ ∀ e' ∈ P, ¬ e' ⊆ C)
    have hbij : (U.powerset.filter fun A ↦ ∀ e' ∈ insert e P, ¬ e' ⊆ A).card =
        (validE ×ˢ validRest).card := by
      refine Finset.card_bij (fun A _ ↦ (A ∩ e, A \ e)) ?_ ?_ ?_
      · intro A hA
        simp only [Finset.mem_filter, Finset.mem_powerset] at hA
        simp only [Finset.mem_product, validE, validRest, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨⟨Finset.inter_subset_right, fun heq ↦ ?_⟩,
          ⟨Finset.sdiff_subset_sdiff hA.1 subset_rfl, fun e' he' hsub ↦
            hA.2 e' (Finset.mem_insert_of_mem he') (hsub.trans Finset.sdiff_subset)⟩⟩
        exact hA.2 e (Finset.mem_insert_self e P) (heq ▸ Finset.inter_subset_left)
      · intro A₁ _ A₂ _ h
        simp only [Prod.mk.injEq] at h
        ext x
        by_cases hx : x ∈ e
        · have := Finset.ext_iff.mp h.1 x
          simpa [Finset.mem_inter, hx] using this
        · have := Finset.ext_iff.mp h.2 x
          simpa [Finset.mem_sdiff, hx] using this
      · intro ⟨B, C⟩ hBC
        simp only [Finset.mem_product, validE, validRest, Finset.mem_filter,
          Finset.mem_powerset] at hBC
        refine ⟨B ∪ C, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.union_subset (hBC.1.1.trans he_sub) (hBC.2.1.trans Finset.sdiff_subset),
            fun e' he' hsub ↦ ?_⟩
          rcases Finset.mem_insert.mp he' with heq | he'P
          · subst heq
            have : e' ⊆ B := by
              intro x hx
              rcases Finset.mem_union.mp (hsub hx) with hxB | hxC
              · exact hxB
              · exact absurd hx (Finset.mem_sdiff.mp (hBC.2.1 hxC)).2
            exact hBC.1.2 (Finset.Subset.antisymm hBC.1.1 this)
          · have hsubC : e' ⊆ C := by
              intro x hx
              rcases Finset.mem_union.mp (hsub hx) with hxB | hxC
              · have hxU : x ∈ U \ e := hP_sub' e' he'P hx
                exact absurd (hBC.1.1 hxB) (Finset.mem_sdiff.mp hxU).2
              · exact hxC
            exact hBC.2.2 e' he'P hsubC
        · ext x
          · simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hxB | hxC, hxe⟩
              · exact hxB
              · exact absurd hxe (Finset.mem_sdiff.mp (hBC.2.1 hxC)).2
            · intro hxB
              exact ⟨Or.inl hxB, hBC.1.1 hxB⟩
          · simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨hxB | hxC, hxe⟩
              · exact absurd (hBC.1.1 hxB) hxe
              · exact hxC
            · intro hxC
              exact ⟨Or.inr hxC, (Finset.mem_sdiff.mp (hBC.2.1 hxC)).2⟩
    rw [hbij, Finset.card_product]
    have hvalidE : validE.card = 3 := by
      have h1 : validE = e.powerset.erase e := by
        ext B; simp [validE, and_comm]
      rw [h1, Finset.card_erase_of_mem (Finset.mem_powerset_self e),
        Finset.card_powerset, he_card]
      norm_num
    have hcard_sdiff : (U \ e).card = U.card - 2 := by
      rw [Finset.card_sdiff_of_subset he_sub, he_card]
    rw [hvalidE, ih (U \ e) hP_sub' hP_card' hP_disj', hcard_sdiff,
      Finset.card_insert_of_notMem heP, pow_succ', Nat.sub_sub]
    ring_nf

end JSP000616
