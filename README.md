# Hodge-Jacobi Topology Special Series Vol. III - Lean 4.36.0 Formal Verification Archive

Mathlib-free Lean 4.36.0 / Lake 5.0 (`HodgeVol3` + `HodgeVol3Audit`) 100% standalone formal verification archive for *Hodge--Jacobi Topology Special Series --- Volume III: Four-Dimensional Hodge-Star Gauge Splitting, Non-Abelian 3-Cube Bianchi Holonomy, BPST Instanton Saturation, Fenichel NHIM Contraction, and D106 Solenoidal Maxwell--MHD Divergence Cleaning* (`v1.5-Quad-Final`):

* **Preprint DOI (Live):** `https://doi.org/10.5281/zenodo.25086153`
* **Companion Software DOI (Live):** `https://doi.org/10.5281/zenodo.25120497`
* **Upstream Live Lean Anchors:** Hodge Vol. II `https://doi.org/10.5281/zenodo.25094684` (84/84, Preprint `10.5281/zenodo.25043019`, SW `10.5281/zenodo.25085865`) | Hodge Vol. I `https://doi.org/10.5281/zenodo.25046523` (50/50, Preprint `10.5281/zenodo.25005179`, SW `10.5281/zenodo.25042701`) | TriBody Vol. IV `https://doi.org/10.5281/zenodo.25009624` (66/66) | Foundry Anchor (`QdVol7Core`) `https://doi.org/10.5281/zenodo.24883898` (95/95)
* **Archive Role:** 100% standalone Lean 4.36.0 verification repository (zero Mathlib, zero cross-volume dependencies, and zero theorem overlap with `QdVol7Core`, `TriBodyVol1..4`, `HodgeVol1`, or `HodgeVol2`)
* **Kernel Audit:** Audited via `lake exe hodge_vol3_audit` (`KERNEL_ONLY`, `0 sorry`, `0 Classical.choice`, `0 SAT_LRAT_CERT`, `0 native_decide`, verified via `lake env leanchecker -v HodgeVol3`)

## Core Paper Contracts (Appendix B Blueprint & Monograph Gates)

* `HodgeVol3.HodgeStar4D.involution_intertwiner_and_helicity` (`IVV-HODGE-V3-01`, Theorem 2.2)
* `HodgeVol3.GaugeSplitting.projector_6d_idempotence_and_bogomolnyi` (`IVV-HODGE-V3-02`, Proposition 3.1)
* `HodgeVol3.BpstInstanton.thooft_eta_duality_and_gl3_exact` (`IVV-HODGE-V3-03`, Theorem 4.2 & Remark 4.3)
* `HodgeVol3.CubicalTorus3D.curl_grad_and_div_curl_zero` (`IVV-HODGE-V3-04`, Theorem 5.2)
* `HodgeVol3.HelmholtzProjection.plaquette_curl_invariance_under_gradient` (`IVV-HODGE-V3-04`, Theorem 5.2)
* `HodgeVol3.LatticeBianchi.mat2_cyclic_trace_gauge_invariance` (`IVV-HODGE-V3-05`, Theorem 3.2)

## Modules (14 Submodules + Audit)

* `HodgeVol3.AlgHelpers`: Zero-dependency `Vec6`, `GaussInt` (`Z[i]`), square/norm nonnegativity, and zero-norm characterization (`dot6 v v = 0 <-> v = 0`).
* `HodgeVol3.DyadicD106`: Exact Knuth `twoSum`, `fastTwoSum`, Dekker--Veltkamp `C = 2^27 + 1` split multiplication, Sterbenz difference, and `2^53` vs `2^106` (`> 15` decade) separation.
* `HodgeVol3.HodgeStar4D` & `HodgeVol3.HodgeStar4DExt` (`IVV-HODGE-V3-01`): Euclidean `*_E^2 = +I_6`, Lorentzian `*_L^2 = -I_6`, special-orthogonal PNT intertwiner `R in SO(6) intersect GL_6(Z)` (`det R = +1`, `R *_PNT R^T = *_E`), `eta_(2)`-self-adjointness, Riemann--Silberstein `+/- i` helicity, Lorentz EM invariants, `+/- 1` eigenbases, `T^4(2)` `256`-cell complex (`chi = 0`), and 4D cubical `d1 * d0 = 0`.
* `HodgeVol3.GaugeSplitting` & `HodgeVol3.GaugeSplittingExt` (`IVV-HODGE-V3-02`): Orthogonal projectors `P_+/-`, self-adjointness, universal Bogomolnyi inequalities, exact self-dual / anti-self-dual saturation `iff` characterizations, 3-color `SU(2)` norm splitting, and scaled Eq. (3.2) benchmark verification (`105625` / `422500`).
* `HodgeVol3.BpstInstanton` & `HodgeVol3.BpstInstantonExt` (`IVV-HODGE-V3-03`): Full 't Hooft antisymmetry, mutual orthogonality, all 256 Kronecker contraction identities, `su(2)` commutators, symbolic proof of all 18 `F^reg` curvature components + 3-color self-duality, Gaussian-integer quaternionic unitarity `Q^dag Q = r^2 I_2`, symbolic proof of all 12 quaternionic gauge equivalence components `g A^reg g^dag + g dg^dag = A^sing`, universal quintic GL3 exactness, and all 4 Fenichel NHIM contraction bounds (`t in {0.5, 1, 2, 3} s`).
* `HodgeVol3.CubicalTorus3D` & `HodgeVol3.HelmholtzProjection` (`IVV-HODGE-V3-04`): Arbitrary-grid periodic `d1 * d0 = 0` and `d2 * d1 = 0`, concrete `T^3(3)` (`27,81,81,27`) basis checks across all 2187 pairs, `L_0` Fourier spectrum multiplicities `{0^1, 3^6, 6^12, 9^8}`, universal `ker(L_0) = const` (`b_0 = 1`), discrete adjointness `<B, d0 phi> = <d0^T B, phi>`, Faraday curl invariance, and Helmholtz `L^2` Pythagoras conservation.
* `HodgeVol3.LatticeBianchi` & `HodgeVol3.LatticeBianchiExt` (`IVV-HODGE-V3-05`): `2x2` and `3x3` matrix associativity, cyclic trace & conjugation invariance `Tr(G M H) = Tr(M)`, multiplicative `det_2`, non-Abelian `[A, B] != 0` witness, symbolic non-Abelian 3-cube Bianchi closure `W_lower * W_upper^dag = I`, 8-corner site-gauge covariance for all 6 faces + `W_lower` + `W_upper`, and universal free-group inverse cancellation `reduceWord (w ++ wordInv w) = []`.
* `HodgeVol3.CohomologySpectralExt`: Concrete $T^3(3)$ harmonic 1-forms ($b_1=3$) & 2-forms ($b_2=3$), actual 27-vertex $L_0$ eigenvectors ($\lambda\in\{0,3,6,9\}$), trace moments (162/1134), adjointness, `det3_mul`, 't Hooft Parseval completeness, and gauge-rotated self-duality.
* `HodgeVol3.CompletenessClosures`: Unified gate-level closure theorems (`V3-01..05`).
* `HodgeVol3Audit` (`hodge_vol3_audit`): Lake executable auditing all `HodgeVol3` theorems via `Lean.collectAxioms` into `generated/proof-manifest.json`.

## Formal Scope (Strict Scope Boundary & Governance)

* **Governance (`ZERO_PRIZE_OR_CLAY_INSTITUTE_AFFILIATION`):** Strictly finite-dimensional cochain, finite-lattice Hodge-star, `SU(2)/SU(3)` Wilson plaquette, classical BPST instanton, and `T^3` DEC Maxwell--MHD theorems; zero Millennium Problem or Clay Mathematics Institute claims.
* **Proven in Mathlib-Free Lean 4.36.0 (`KERNEL_ONLY`):** All audited algebraic, topological, `D106`, BPST, `T^3(3)` Helmholtz, and non-Abelian 3-cube lattice theorems recorded in `generated/proof-manifest.json`.
* **Outside Lean Scope (Verified Classically & Numerically):** Floating-point Knuth--Dekker solver convergence loops across `T^3(3)` (`verify_hodge_vol3.py`, Preprint DOI `10.5281/zenodo.25086153`, Live Software DOI `10.5281/zenodo.25120497`).
* **Next Concluding Series Target:** Hodge Vol. IV Grand Capstone (Reserved Preprint DOI `10.5281/zenodo.25120328`).

## Build & Verify

```bash
lake build && lake exe hodge_vol3_audit && lake env leanchecker -v HodgeVol3
sha256sum -c SHA256SUMS
```
# HODGE-SPECIAL-VOL-III-YANG-MILLS-HODGE-STAR-DIVFREE-Lean_Formalization
