# Independent Lean Verification Report: JSP-000616 (Erdős Problem #748)

## Overall Verdict

**Verification passed.**

At commit `2a2a50dd1413770e81cf3c3eb20ba98cc035b138` of [`lluiseriksson/jsp-000616-lean`](https://github.com/lluiseriksson/jsp-000616-lean), the Lean 4.34.1 formalization completely and unconditionally proves all requirements of **JSP-000616** (Erdős Problem #748, the Cameron–Erdős conjecture on the number of sum-free subsets of $\{1, \dots, n\}$, originally solved by Sapozhenko 2003 and Green 2004). All six audited target declarations compile cleanly from source in an isolated checkout with zero warnings, zero `sorry`, zero `admit`, zero `native_decide`, and depend solely on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

### Explicit Conclusion

1. **Does the proof address the specified original problem?** **Yes.** `JSP000616.f n` counts sum-free subsets of $\{1, \dots, n\}$ and `JSP000616.f_eq_set_def` formally establishes exact equality with the `Set ℕ` predicate (`{A : Set ℕ | A ⊆ Set.Icc 1 n ∧ ∀ a ∈ A, ∀ b ∈ A, a + b ∉ A}`). The main theorems cover the logarithmic asymptotic (`erdos_748`, matching `FormalConjectures` Erdős #748 verbatim), the exact $\Theta(2^{n/2})$ Cameron–Erdős bounds (`erdos_748_lower_bound`, `erdos_748_green_sapozhenko`, `erdos_748_isTheta`), and the stronger parity-dependent asymptotic limits (`erdos_748_asymptotic`).
2. **Did the specified commit actually pass verification?** **Yes.** Commit `2a2a50dd1413770e81cf3c3eb20ba98cc035b138` passed both the official `TheJustinSunPrize/awards` `lean-verify/scripts/audit.py` preflight and full clean-source isolated run (`mechanical_status: standard_axioms_only`, `inputs_stable: true`, `exit_code: 0`) and the public GitHub Actions Lean CI workflow ([run `48739608816`](https://github.com/lluiseriksson/jsp-000616-lean/actions/runs/48739608816), `build` passed in `3m44s`).
3. **Does it fully solve the original problem?** **Yes.** Every requirement of JSP-000616 / Erdős Problem #748 (the $\Theta(2^{n/2})$ Cameron–Erdős bound, the logarithmic limit $\log_2(f(n))/n \to 1/2$, and the parity-dependent constants $c_0, c_1 > 0$) is proved unconditionally with zero placeholders, zero custom axioms, and zero unproved lemmas.
4. **Does it meet the Lean completeness requirements for this verification?** **Meets.** All mechanical, semantic, and trust-scope checks pass with full coverage and standard axioms only.

---

## Verified Revision and Environment

| Field | Value |
| --- | --- |
| Problem ID | `JSP-000616` (Erdős Problem #748, Cameron–Erdős Conjecture) |
| Problem Source | `TheJustinSunPrize/awards` `problems/catalog-0601-0700.md#JSP-000616`, `https://www.erdosproblems.com/748` |
| Repository | `https://github.com/lluiseriksson/jsp-000616-lean` |
| Verified Commit (Commit A) | `2a2a50dd1413770e81cf3c3eb20ba98cc035b138` |
| Toolchain (`lean-toolchain`) | `leanprover/lean4:v4.34.1` |
| Verified Lake Binary | `Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)` |
| Verified Lean Binary | `Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)` |
| Public CI Run (Commit A) | `https://github.com/lluiseriksson/jsp-000616-lean/actions/runs/48739608816` (job `149828333397`, `✓ build in 3m44s`) |
| Auditor Script | `TheJustinSunPrize/awards/skills/lean-verify/scripts/audit.py` (`script_sha256`: `5db45dddcb4d588bc27e7c7161fbca5cedaa3e73e1c40843d21f5a214323cd07`) |
| Audit Manifest SHA-256 | `73886c82058c532260e48f9f7605842df5d2f084e09a194d783ba29503d6bdbe` |
| Verification Levels Completed | Static review, clean-source Lean 4.34.1 build (`lake build`), official `audit.py preflight` and `audit.py run` per-target elaboration and `#print axioms`, public GitHub Actions CI |
| Trust Scope | Lean 4.34.1 kernel, Mathlib v4.34.1 (pre-cached `.lake/packages` matching `lake-manifest.json`), standard axioms `[propext, Classical.choice, Quot.sound]` only |

---

## Tracked Input File Integrity (`inputs_stable: true`)

Verified identical before and after `audit.py run` (`git_status: ""`, `ready_for_target_checks: true`, `issues: []`):

| File | SHA-256 |
| --- | --- |
| `JSP000616/Defs.lean` | `5ff9dc36570477039c0b692f6c71c21d564ddf7530fb48ec6a42fb14b408e392` |
| `JSP000616/Main.lean` | `79b1dea8746afaba30029d1b83ceaf2e96695e9bff9c29da64c6574254dadff7` |
| `lakefile.toml` | `d29fe81fc151d7bd2a66eaca246df0d9769cad5b847b865ab7469fdf953be4cc` |
| `lake-manifest.json` | `088c11f204b434bd53541ce34f162849449f42cef6976eb002cac8c7c60df8fa` |
| `lean-toolchain` | `d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b` |

Total Lean source size: 6,388 lines across 6 files (`JSP000616.lean`, `JSP000616/Defs.lean`, `JSP000616/UpperThird.lean`, `JSP000616/Structure.lean`, `JSP000616/FourierContainer.lean`, `JSP000616/Main.lean`). Static scan for banned tokens (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `opaque`) returned 0 matches.

---

## Automated Target Audit Results (`audit.py run`)

Overall `mechanical_status`: **`standard_axioms_only`** | `inputs_stable`: **`true`** | `exit_code`: **`0`**.

| Target ID | Declaration | Module / Source | Build & Elaborate | Warnings | Audit Status | Axioms |
| --- | --- | --- | --- | --- | --- | --- |
| `erdos_748` | `JSP000616.erdos_748` | `JSP000616.Main` (`JSP000616/Main.lean`) | Clean (`exit_code: 0`) | 0 (`sha256: e3b0c442...`) | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `erdos_748_lower_bound` | `JSP000616.erdos_748_lower_bound` | `JSP000616.Main` (`JSP000616/Main.lean`) | Clean (`exit_code: 0`) | 0 (`sha256: e3b0c442...`) | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `erdos_748_green_sapozhenko` | `JSP000616.erdos_748_green_sapozhenko` | `JSP000616.Main` (`JSP000616/Main.lean`) | Clean (`exit_code: 0`) | 0 (`sha256: e3b0c442...`) | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `erdos_748_asymptotic` | `JSP000616.erdos_748_asymptotic` | `JSP000616.Main` (`JSP000616/Main.lean`) | Clean (`exit_code: 0`) | 0 (`sha256: e3b0c442...`) | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `erdos_748_isTheta` | `JSP000616.erdos_748_isTheta` | `JSP000616.Main` (`JSP000616/Main.lean`) | Clean (`exit_code: 0`) | 0 (`sha256: e3b0c442...`) | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |
| `f_eq_set_def` | `JSP000616.f_eq_set_def` | `JSP000616.Defs` (`JSP000616/Defs.lean`) | Clean (`exit_code: 0`) | 0 (`sha256: e3b0c442...`) | `standard_axioms_only` | `propext`, `Classical.choice`, `Quot.sound` |

Note: `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` is the SHA-256 digest of an empty output stream, confirming zero warnings or diagnostics during `lake env lean` elaboration of both `JSP000616/Main.lean` and `JSP000616/Defs.lean`.

---

## Semantic Requirement Coverage

| Requirement | Catalog / Problem Statement | Formalized Declarations | Coverage |
| --- | --- | --- | --- |
| Definition fidelity | $f(n)$ counts all sum-free subsets $A \subseteq \{1, \dots, n\}$ (i.e., $a + b \notin A$ for all $a, b \in A$). | `JSP000616.IsSumFree`, `JSP000616.f`, `JSP000616.f_eq_set_def` | **Full** |
| Logarithmic asymptotic | $\lim_{n \to \infty} \frac{\log_2 f(n)}{n} = \frac{1}{2}$ (FormalConjectures Erdős #748). | `JSP000616.erdos_748` | **Full** |
| Cameron–Erdős $\Theta(2^{n/2})$ bound | $2^{n/2} \le f(n) \le C \cdot 2^{n/2}$ for all $n \in \mathbb{N}$ and $f(n) = \Theta(2^{n/2})$. | `JSP000616.erdos_748_lower_bound`, `JSP000616.erdos_748_green_sapozhenko`, `JSP000616.erdos_748_isTheta` | **Full** |
| Parity-dependent asymptotic constants | There exist $c_0, c_1 > 0$ such that $f(2m)/2^m \to c_0$ and $f(2m+1)/2^{(2m+1)/2} \to c_1$. | `JSP000616.erdos_748_asymptotic` | **Full** |

---

## Proof Architecture Summary

The formalization implements the full unconditional proof following Ben Green (2004, *Bull. London Math. Soc.* 36, 769–778) and Alexander Sapozhenko (2003, *Dokl. Akad. Nauk* 393, 749–752):

1. **`JSP000616/Defs.lean` (208 lines):** Core definitions (`IsSumFree`, `sumFreeSubsets`, `f`), equivalence to the `Set ℕ` definition (`f_eq_set_def`), and the elementary lower bound `2^(n/2) ≤ f n` from odd subsets and upper-half subsets.
2. **`JSP000616/UpperThird.lean` (1,769 lines):** Exact container-style counting of sum-free subsets contained in $(n/3, n]$, including the odd-element vs. upper-half dichotomy and quantitative exponential-decay bounds on non-extremal families, establishing the parity-dependent limits $c_0, c_1 > 0$ for sum-free sets supported in $(n/3, n]$.
3. **`JSP000616/Structure.lean` (1,382 lines):** Additive-combinatorial structural classification (Green's Proposition 7) showing that dense subsets of $\{1, \dots, N\}$ with few additive triples either have density $\le 1/2$ and lie close to odd numbers or to the upper half $(N/2, N]$.
4. **`JSP000616/FourierContainer.lean` (2,177 lines):** Discrete Fourier analysis on $\mathbb{Z}/p\mathbb{Z}$ (Parseval, convolution, Bohr-type regularity, and Green's Fourier container family $\mathcal{F}$ of size $2^{o(n)}$ covering every sum-free subset of $\{1, \dots, n\}$ by containers with $o(n^2)$ Schur triples).
5. **`JSP000616/Main.lean` (847 lines):** Assembly of the container family with the structural stability theorem and upper-third analysis to prove `erdos_748_green_sapozhenko`, `erdos_748_asymptotic`, `erdos_748_isTheta`, and `erdos_748`.
