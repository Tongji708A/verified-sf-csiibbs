# `[Preliminary Work]` `verified-sf-csiibbs`: Quadratic-Twist Collapse & Zero-Key Universal Forgery Cryptanalysis of `CSI-IBBS` (`arXiv:2509.06127v1`) and Certified Binary-Twist Repair (`SF-CSIIBBS`) in Lean 4.31.0 & C11

> [!WARNING]
> **Status: unreviewed preliminary analysis.** This work has not been peer reviewed, and the original authors have not yet been contacted. The findings, attack models, and benchmark figures may contain errors or overstatements; the C11 baselines are mostly our own reimplementation of the original scheme, and the Lean proofs cover simplified algebraic models, not the full protocol. Corrections from the original authors and the community are welcome via GitHub issues.


> [!NOTE]
> **Preliminary Work, Disclaimer & Original Authors' Rights Notice**
> - **Preliminary Work Status**: This repository and its companion manuscript (`paper/main.pdf`) constitute an **unrefereed preliminary working draft** (December 2026, not yet peer-reviewed), shared strictly `"AS IS"` without warranty of any kind for academic verification and discussion.
> - **Original Authors' Rights**: All intellectual property, credit, and rights for the external scheme analyzed in this study — **`CSI-IBBS`** (*"CSI-IBBS: Identity-Based Blind Signature using CSIDH"*, `arXiv:2509.06127v1`, by Soumya Bhoumik, Sarbari Mitra, Rohit Raj Sharma, and Kuldeep Namdeo) — belong exclusively to its original authors. This repository provides an independent machine-checked Lean 4.31.0 formalization, reproducible C11 live Meyer–Reith Vélu isogeny benchmarks, and a repaired certified binary-twist group-action construction (`SF-CSIIBBS`).
> - **Author & Affiliation**: **Hao Xu** (`hxu@tongji.edu.cn`), College of Electronic and Information Engineering, Tongji University, Shanghai, China.

---

## 1. What Problems We Found in `CSI-IBBS` (`arXiv:2509.06127v1`) & How We Improved It (`SF-CSIIBBS`)

`CSI-IBBS` (`arXiv:2509.06127v1`) proposes a CSIDH-based identity-based identification protocol (`IBID`, Fig. 1) and identity-based blind signature scheme (`IBBS`, Section 4.3), claiming perfect completeness, statistical blindness, honest-verifier zero-knowledge (`HVZK`), special soundness, and adaptive chosen-identity unforgeability (`EUF-CMA-CIDA`). Our formal and live supersingular Montgomery-curve audit uncovered **five polynomial-time breaks (`1,000 / 1,000` across `1,000` live Meyer–Reith Vélu isogeny trials over $\mathbb{F}_{1021019}$)** refuting every setup, correctness, privacy, and unforgeability claim:

| Failure ID | Target in `CSI-IBBS` (`arXiv:2509.06127v1`) | Root Mathematical / Geometric Defect | Empirical Break (`1,000` Live Vélu C11 Trials on AMD Ryzen TR 7960X) | Our Improvement in `SF-CSIIBBS` |
| :--- | :--- | :--- | :--- | :--- |
| **`ATK-1`** | `IBID.Setup` (line 397), `IBBS.Setup` (line 569) & **Table 3 (`n = 46..148`, line 1127)** | Demands a size-$n$ super-exceptional set $\mathbf{c} \subseteq \mathbb{Z}_N$; any super-exceptional set satisfies $|\mathbf{c}| \le (q_{\min}(N)-1)/2$, and CSIDH-512's class number satisfies $3 \mid N$ and $37 \mid N$ | Max super-exceptional set size is **`1` on full $\mathbb{Z}_N$** (`18` on $\mathbb{Z}_{N/3}$), strictly below required $n \in \{46, 58, 74, 111, 148\}$ | Eliminates exceptional sets completely; operates natively over the full $258$-bit `CSIDH-512` class group $\mathbb{Z}_N$ |
| **`ATK-2`** | `IBID` (Fig. 1 line 421, §5.1 line 826) & `IBBS` (§4.3 lines 584–641, §5.2 lines 909–918) | Quadratic twist $E_A \mapsto E_{-A}$ around $E_0$ negates the **entire** exponent of $X_i = [\mathfrak{g}^{x_i + u_i s c_i}] * E_0$ (`X_i^{-1} = [g^{-x_i - u_i s c_i}] * E_0`); any linear response patch at $(\tilde{c}=0, v=-1)$ algebraically extracts $s_\delta$ | **`0 / 1000` (`0.0%`)** honest `IBID` verify & **`0 / 1000` (`0.0%`)** honest `IBBS` verify (both verbatim and `+`-sign patched, even on prime subgroup $N'=127$ with valid super-exceptional set!) | Anchors $2$-curve OR public key $(X_0, X_1)$ directly at twist-fixed $E_0$ ($E_0^{-1} = E_0$) -> **`1000 / 1000` (`100.0%`)** live Vélu & $258$-bit completeness |
| **`ATK-3`** | `IBBS.Verify` (lines 630–641) & **§5.2 `EUF-CMA-CIDA` (lines 924–931)** | Uncertified $\mathsf{pk}_{\mathsf{id}}$ + binary twist exponent $\tilde{\mathbf{u}}_0 = \mathcal{H}(\mathsf{id}^* \parallel \mathbf{X}_0) \in \{\pm 1\}^n$: setting $X_{0,i} = [\mathfrak{g}^{\alpha_i}] * E_{0,i}$ (`\Delta_{TV} = 0` uniform!) aligns $(X_{0,i})^{\tilde{u}_{0,i}} = [\mathfrak{g}^{\tilde{u}_{0,i}\alpha_i}] * E_{0,i}^{\tilde{u}_{0,i}}$ across all $n$ coordinates at once | **`1000 / 1000` (`100.0%`)** `0`-key, `0`-query universal identity forgery on arbitrary $(\mathsf{id}^*, m^*)$ in **1 hash call** | Twist-free $32$-round $16$-ary multi-target `CSI-FiSh` KGC credential ($16^{32} = 2^{128}$) binding $(\mathsf{id}, X_0, X_1)$ -> **`0 / 1000`** forgeries |
| **`ATK-4`** | `IBBS.U_1` (line 599) & **§5.2 Blindness Proof (lines 919–923)** | Blinds ternary $\mathbf{c} \in \{-1,0,1\}^n$ by binary units $\mathbf{v}_0, \mathbf{v}_1 \in \{\pm 1\}^n$, leaving zero positions invariant ($c^*_i = 0 \iff \tilde{c}_{0,i}\tilde{c}_{1,i} = 0$) | **`1000 / 1000` (`100.0%`, `Adv = 0.500`)** 2-session blindness linkability | Binary group challenge space $(\{\pm 1\}^{128}, \odot)$ (`0` removed!) yields unique `1`-to-`1` blinding bijection -> **exact $\Delta_{\mathrm{TV}} = 0$** (`Adv = 0.007`) |
| **`ATK-5`** | Fig. 2 `HVZK` (§4.1.1 lines 534–542), `Special Soundness` (§4.1.2 line 554) & Key Sizes (Table 3) | Simulated branch $c_{1-\delta,i} \in \{\pm 1\}$ never outputs `0`; line-554 extractor `(r - r')/(c - c')` outputs sign-inverted $-x_0$ (or $-x_{0,1} - 2 u_{0,1} s_0 c_1$); $2n$-curve UPK needs `16.4 KB` | **`1000 / 1000`** secret branch-$\delta$ leak, **`1000 / 1000`** HVZK distinguisher, **`0 / 1000`** valid Fig. 2 witness extraction | Domain check $\mathbf{c}^* \in \{\pm 1\}^n$ ($\Delta_{\mathrm{TV}} = 0$ WI, `Adv = 0.005`), sign-corrected $(r' - r)\cdot 2^{-1} \bmod N$ (`1000 / 1000`), **`124×` smaller USK (`33 B`)**, **`17.1×` smaller MPK (`960 B`)** |

---

## 2. What We Accomplished (`28` Machine-Checked Lean 4.31.0 Theorems, Zero `sorry`)

All `28` theorems across four modules compile from scratch under Lean `v4.31.0` + Mathlib `v4.31.0` with `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` and pass `#print axioms` audit in `VerifiedSFCSIIBBS/Audit/Axioms.lean` (`0 sorryAx`, `0` custom axioms):

| Module | Lean Theorem Identifier | Formalized Statement |
| :--- | :--- | :--- |
| `CSIIBBSFalsification` | `super_exceptional_mod_three_at_most_one` | Any two integers coprime to $3$ satisfy $3 \mid (c_1 - c_2) \lor 3 \mid (c_1 + c_2)$ (`ATK-1a`) |
| `CSIIBBSFalsification` | `csidh512_class_number_divisible_by_3_and_37` | Exact $258$-bit `CSIDH-512` class number satisfies $3 \mid N$, $37 \mid N$, $2 \nmid N$, and $(37-1)/2 < 74$ (`ATK-1b`) |
| `CSIIBBSFalsification` | `orig_ibid_negative_challenge_completeness_defect` | Honest `IBID` at $v = -1$ produces $K' - K = -(2 u s c) \neq 0$ (`ATK-2a`) |
| `CSIIBBSFalsification` | `orig_ibbs_zero_challenge_negative_blinder_defect` | Honest `IBBS` at $(\tilde{c} = 0, v = -1)$ produces $\tilde{Z}_\delta - Z_\delta = 2 u s c$ (`ATK-2b`) |
| `CSIIBBSFalsification` | `twist_blinded_gaip_completeness_impossibility` | Any $\tilde{r}$ matching twist-blinded $Z_\delta$ at $(\tilde{c}=0, v=-1)$ satisfies $2 u c s = w - y - \tilde{r}$ |
| `CSIIBBSFalsification` | `orig_ibbs_zerokey_universal_rogue_forgery` | Rogue $X_{0,i} = \alpha_i + E_{0,i}$ passes verbatim `IBBS.Verify` across all $u_0 \in \{\pm 1\}, \hat{c} \in \{-1,0,1\}$ without $s_0$ (`ATK-3`) |
| `CSIIBBSFalsification` | `orig_ibbs_ternary_zero_support_blindness_and_branch_leak` | Unit blinders $v_0^2 = v_1^2 = 1$ preserve $c v_0 v_1 = 0 \iff c = 0$ while $c_{\mathrm{od}}^2 = 1 \implies c_{\mathrm{od}} \neq 0$ (`ATK-4/5`) |
| `TwistCompatibleCompleteness` | `quadratic_twist_action_sign_law` | Torsor shift + twist involution around $E_0$ for $v^2 = 1$ |
| `TwistCompatibleCompleteness` | `sf_kgc_multitarget_credential_completeness` | Twist-free $16$-ary multi-target `CSI-FiSh` KGC credential completeness |
| `TwistCompatibleCompleteness` | `sf_ibid_binary_twist_completeness` | Repaired `SF-IBID` completeness across $v \in \{-1, +1\}$ |
| `TwistCompatibleCompleteness` | `sf_csiibbs_active_branch_completeness` | Exact $\tilde{Z}_\delta = Z_\delta$ completeness on the active witness branch $\delta$ |
| `TwistCompatibleCompleteness` | `sf_csiibbs_simulated_branch_completeness` | Exact $\tilde{Z}_{1-\delta} = Z_{1-\delta}$ completeness on the simulated branch $1 - \delta$ |
| `TwistCompatibleCompleteness` | `sf_csiibbs_binary_challenge_product_unblinding` | Binary multiplicative challenge product $\tilde{c}_\delta \cdot \tilde{c}_{1-\delta} = c$ for $v_0^2 = v_1^2 = c^*_{1-\delta}{}^2 = 1$ |
| `TwistCompatibleCompleteness` | `sf_csiibbs_full_end_to_end_verification_identity` | End-to-end $n$-coordinate vectorized `SF-CSIIBBS` completeness across both branches |
| `StatisticalBlindnessWI` | `pm1_unit_mul_involution_self_inverse` | Multiplication by $c^* \in \{\pm 1\}$ is a self-inverse bijection on `SignUnit` |
| `StatisticalBlindnessWI` | `unique_blinding_factor_recovery_bijection` | Exact `1`-to-`1` `(v, w)` blinding-state bijection (`\Delta_{TV} = 0` malicious-signer blindness) |
| `StatisticalBlindnessWI` | `recovered_blinding_state_reproduces_exact_commitment_curve` | Uniquely recovered `(v_rec, w_rec)` maps signer curve $Y$ identically onto verifier curve $\tilde{Z}$ |
| `StatisticalBlindnessWI` | `recovered_blinding_state_reproduces_exact_blinded_challenge` | Uniquely recovered `(v0_rec, v1_rec)` maps hash $c$ identically onto signer query $c^*$ |
| `StatisticalBlindnessWI` | `witness_branch_challenge_split_symmetry` | Identical uniform challenge-pair bijection under $\delta = 0$ and $\delta = 1$ (`\Delta_{TV} = 0` WI) |
| `StatisticalBlindnessWI` | `unique_torsor_response_given_commitment_and_challenge` | Conditional response uniqueness $r_1 + c_b X = r_2 + c_b X \implies r_1 = r_2$ |
| `StatisticalBlindnessWI` | `s2_domain_check_blocks_zero_challenge_probe` | `SF-S2` binary domain check deterministically rejects $c^* = 0$ branch-probing queries |
| `GAIPSoundnessFootprint` | `orig_fig2_extractor_outputs_negated_nonwitness` | Line-554 extractor outputs $-x \neq +x$ on $(+1, -1)$ Fig. 2 forks |
| `GAIPSoundnessFootprint` | `orig_ibbs_zero_minus1_fork_contaminated_by_master_secret` | `(0, -1)` `IBBS` fork yields $\tilde{r}_0 - \tilde{r}_{-1} = -x - 2 u s c$ |
| `GAIPSoundnessFootprint` | `sf_csiibbs_binary_fork_determines_exact_branch_divergence` | $c_0 c_1 \neq c'_0 c'_1 \implies c_0 \neq c'_0 \lor c_1 \neq c'_1$ |
| `GAIPSoundnessFootprint` | `sf_csiibbs_sign_corrected_special_soundness_extractor` | $(r_{\mathrm{neg}} - r_{\mathrm{pos}}) \cdot 2^{-1} \bmod N = x$ recovers exact full witness scalar $x_b$ |
| `GAIPSoundnessFootprint` | `sf_kgc_fork_extracts_mt_gaip_difference` | KGC fork extracts $15$-MT-GAIP solution $s_d - s_{d'} = t' - t$ (and $s_d$ when $d' = 0$) |
| `GAIPSoundnessFootprint` | `sf_csiibbs_128bit_challenge_space_and_key_compression` | $16^{32} = 2^{128}$ soundness + `17.1×` MPK, `124×` USK, `14.0×` UPK, `2.62×` total wire compression |
| `GAIPSoundnessFootprint` | `sf_csiibbs_extract_group_action_speedup` | `SF-Extract` uses `34` class-group actions vs `256` (`> 7.5×` speedup) |

---

## 3. Open Problems Encountered During Verification & Our Solutions

1. **Open Problem 1 — Avoiding `1`-Millisecond Coordinate-Wise Grinding Attacks in Certificate-Free Group-Action IBC**:
   - *Challenge*: Because $\mathcal{E}\ell\ell_p(\mathcal{O})$ is a torsor without curve-to-curve multiplication, replacing quadratic twists with a $2$-ary master curve table $(E_{b,i,0}, E_{b,i,1})$ across $2n$ coordinate-wise OR keys still allows an attacker to grind $\mathbf{X}_0$ until Hamming mismatch $\le 20$ and then grind $\mathbf{X}_1$ separately on those $20$ coordinates (`~2^{20}` hashes).
   - *Our Solution*: Collapse the user's OR key from $2n = 256$ curves down to **$2$ $E_0$-anchored curves $(X_0, X_1)$** (`128 B`) certified jointly with $\mathsf{id}$ by a twist-free $32$-round $16$-ary multi-target `CSI-FiSh` KGC credential ($16^{32} = 2^{128}$), eliminating exceptional sets, grinding attacks, and $92.9\%$ of UPK size simultaneously.
2. **Open Problem 2 — Why Ternary Challenges $\{-1, 0, +1\}^n$ Break Both Torsor Twist Blinding and Statistical Blindness**:
   - *Challenge*: Over a CSIDH torsor, user blinding $[\mathfrak{g}^w] * Y^v$ ($v \in \{\pm 1\}$) cannot map $0 \leftrightarrow \pm 1$ without knowing the discrete log between $E_0$ and $X_b$; keeping `0` in the challenge monoid forces `0` to remain unblinded under multiplication by units $\{\pm 1\}^n$.
   - *Our Solution*: Restrict challenges strictly to the multiplicative abelian group $(\{\pm 1\}^{128}, \odot)$ and enforce $\mathbf{c}^* \in \{\pm 1\}^{128}$ in `SF-S2`, turning unblinding into an exact `1`-to-`1` involution bijection (`\Delta_{TV} = 0` malicious-signer blindness and `\Delta_{TV} = 0` witness indistinguishability).

---

## 4. Repository Layout & Reproducibility

- `VerifiedSFCSIIBBS/` — 4 Lean 4.31.0 proof modules (`28` zero-`sorry` theorems) + `Audit/Axioms.lean`.
- `experiments/` — Standalone C11 live Meyer–Reith Vélu Montgomery-curve ($E_A / \mathbb{F}_{1021019}$) + $258$-bit `CSI-FiSh` benchmark suite (`sf_csiibbs_eval.c`, `build_c11.bat`, `benchmark_results.json`, `plot_csiibbs_figures.py`).
- `paper/` — Preliminary working paper (`main.pdf`, `main.tex`, `refs.bib`, `figures/fig_csiibbs_evaluation.pdf`).

```bash
lake build
lake env lean VerifiedSFCSIIBBS/Audit/Axioms.lean
```
