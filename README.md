# JSP-000616: Formalization of the Cameron-Erdős Conjecture (Erdős Problem #748)

Clean-room Lean 4 (`v4.34.1`, Mathlib `v4.34.1`) formalization of the **Cameron-Erdős Conjecture** (Erdős Problem #748, `JSP-000616`), originally proved by Ben Green (*Bull. London Math. Soc.* **36** (2004), 769–778) and Alexander Sapozhenko (*Dokl. Akad. Nauk* **393** (2003), 749–752).

## Main Formalized Theorems

Let `f n` be the number of sum-free subsets of `{1, ..., n}` (`JSP000616.f`, proved equal to the Mathlib set definition in `JSP000616.f_eq_set_def`).

| Theorem | Statement | File |
|---|---|---|
| `JSP000616.erdos_748` | `Tendsto (fun n : ℕ ↦ Real.logb 2 (f n) / n) atTop (𝓝 (1 / 2))` | [Main.lean](JSP000616/Main.lean) |
| `JSP000616.erdos_748_lower_bound` | `∀ n : ℕ, (2 : ℝ) ^ ((n : ℝ) / 2) ≤ (f n : ℝ)` | [Defs.lean](JSP000616/Defs.lean) |
| `JSP000616.erdos_748_green_sapozhenko` | `∃ C : ℝ, ∀ n : ℕ, (f n : ℝ) ≤ C * (2 : ℝ) ^ ((n : ℝ) / 2)` | [Main.lean](JSP000616/Main.lean) |
| `JSP000616.erdos_748_asymptotic` | `∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ Tendsto (fun m ↦ f (2 * m) / 2 ^ m) atTop (𝓝 c₀) ∧ Tendsto (fun m ↦ f (2 * m + 1) / 2 ^ ((2 * m + 1 : ℝ) / 2)) atTop (𝓝 c₁)` | [Main.lean](JSP000616/Main.lean) |
| `JSP000616.erdos_748_isTheta` | `(fun n : ℕ ↦ (f n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) / 2))` | [Main.lean](JSP000616/Main.lean) |

## Proof Architecture

1. **`JSP000616/Defs.lean`**: Core definitions (`IsSumFree`, `IsSumFreeFinset`, `sumFreeSets`, `f`, `oddInterval`, `additiveTriples`), equivalence with `Set ℕ`, the elementary `2^(n/2)` lower bound, and the disjoint-pair avoidance bound `card_subsets_avoiding_disjoint_pairs`.
2. **`JSP000616/UpperThird.lean`**: Exact Cameron-Erdős fiber decomposition of sum-free subsets in `[⌈(n+1)/3⌉, n]` into `n`-independent fiber weights `w(K)`, together with a 4-piece exponential decay proof `w(K) ≤ C * (999/1000)^K`, establishing exact parity limits `upperThirdSF_tendsto_even` and `upperThirdSF_tendsto_odd` and the uniform bound `upperThirdSF_card_le`.
3. **`JSP000616/Structure.lean`**: Green's Section 4 structural dichotomy for dense almost sum-free sets (`lemma8_popDiff_bound`, `lemma9_good_elements`, `lemma10_popular_subset`, `dense_subset_many_triples`, `zmod_small_diff_same_parity` via Mathlib's `Finset.card_mul_finset_lt_two`, and `proposition7_structure`).
4. **`JSP000616/FourierContainer.lean`**: Finite Fourier analysis on `ZMod p`, Parseval's identity, the symmetric progression kernel `symProg`/`gVal`, granularization (`prop3_good_length`, `prop4_granular_almost_sumfree`), Dirichlet pigeonhole existence of good lengths (`prop5_exists_good_length`), Chernoff binomial-tail bound, and the container theorem `exists_container_family`.
5. **`JSP000616/Main.lean`**: Exponential bound `corollary13_exceptions` on exceptional sum-free sets (neither purely odd nor in the upper two-thirds), overlap bound, and the main theorems (`erdos_748_asymptotic`, `erdos_748_green_sapozhenko`, `erdos_748_isTheta`, `erdos_748`).

## Verification

- **Toolchain**: `leanprover/lean4:v4.34.1`
- **Axioms**: standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`)
- **Zero** `sorry`, `admit`, `axiom`, `native_decide`, or compiler warnings.

```bash
lake exe cache get
lake build
```

## License

MIT License. See [LICENSE](LICENSE).
