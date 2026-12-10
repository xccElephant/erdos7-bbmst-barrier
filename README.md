# A Structural Barrier in the Prime-by-Prime BBMST Union-Bound Framework for the Erdős–Selfridge Odd Covering Conjecture (Erdős Problem #7)

**Author:** Chucheng Xiang (`xcc2020@mail.ustc.edu.cn`, ORCID [`0009-0000-3310-5528`](https://orcid.org/0009-0000-3310-5528))  
**Zenodo DOI:** [`doi:10.5281/zenodo.24947810`](https://doi.org/10.5281/zenodo.24947810) (Concept DOI: [`10.5281/zenodo.24947809`](https://doi.org/10.5281/zenodo.24947809) · [Zenodo Record `24947810`](https://zenodo.org/records/24947810))  
**Preprint:** [`aiXiv:2612.02565`](https://aixiv.online/abs/2612.02565) · [`hexagon:2612.01061`](https://hexagonmath.org/2612.01061) *(pending moderator approval)* · [`paper/paper.pdf`](paper/paper.pdf) ([LaTeX source](paper/paper.tex))  
**Repository:** <https://github.com/xccElephant/erdos7-bbmst-barrier> *(Release [`v1.0.0`](https://github.com/xccElephant/erdos7-bbmst-barrier/releases/tag/v1.0.0))*

> **Scope note:** This repository presents a **negative methodological barrier** for the prime-by-prime additive BBMST distortion union-bound framework ($\sum_p \mu_p(B_p) < 1$). It does **not** prove or disprove the Erdős–Selfridge conjecture (Erdős Problem #7).

## Summary of Verified Results

1. **Exact benchmark reproduction (Suite 1):** Independently reproduces the odd-modulus distortion bounds of Dai–Li–Li–Yi (`arXiv:2611.15110`, November 2026) to six decimal places — $5 \mid Q$ (`0.836492`), $9 \mid Q$ (`0.999443`, adjoint-optimal `0.998825`), $m \ge 15$ (`0.940447`), $m = 13$ (`0.961596`), $m = 11$ (`0.993768`) — as well as odd squarefree closure (`0.452404 < 1`, BBMST 2021) and Gokalp's (`aiXiv:2611.03226`, November 2026) $(v_3, v_5)$ frontier under $7 \nmid Q$ (`(3,2) = 0.975171 < 1`, `(4,1) = 0.816519 < 1`, `(3,3) = 1.024503 > 1`, `(4,2) = 1.053488 > 1`).
2. **Audit of all four surviving branches $m \in \{9, 7, 5, 3\}$ (Suite 2):** Under exact backward-adjoint $\delta_p$ optimization on $p \le 10^5$, exact nonlinear Section 3 directional-convexity joint comparison ($\mathcal{T}_p$, which saves at most `0.0167`–`0.0171`), and exact uniform Shearer prefix blocks, all four surviving branches remain strictly above `1`:
   - $m = 9$: `1.086668` (scalar `1.103346`, Sec. 3 `-0.016678`)
   - $m = 7$ (conditioned on $0 \bmod 7$): `1.173862` (scalar `1.190916`, Sec. 3 `-0.017054`)
   - $m = 5$: `1.265801` (Shearer $\mathcal{P}_0 = \{3,\dots,23\}$) / `1.338657` (scalar+$\mathcal{T}_p$)
   - $m = 3$ (unrestricted odd): `1.495969` (Shearer $\mathcal{P}_0 = \{3,5,7,11\}$; Shearer fails at $\{3,\dots,13\}$) / `1.672473` (scalar+$\mathcal{T}_p$)
3. **Realizable non-covering avoid-$0$ union-bound barrier (Suite 3 — zero Lorentz–Tchen relaxation):**
   - For every odd prime $p \ge 5$ and every exponent $b_p \ge 1$, $p - 2$ full prime-power congruence towers $\{m p^e : 1 \le e \le b_p\}$ pack pairwise disjointly inside $\Omega_p = (\mathbb{Z}/p^{b_p}\mathbb{Z}) \setminus (0 \bmod p)$ (verified inductively and explicitly for $5 \le p \le 101, b_p = 5$).
   - Every avoid-$0$ family ($a_d \equiv 0 \pmod m$ and $p \nmid a_d$ for $d = m p^e$) is non-covering ($0 \pmod Q$ is uncovered) and obeys the exact BBMST conditional valuation law $\mathbb{P}_{\mu_p}(v_p \ge e \mid x_{<p}) = \kappa_p(\alpha_p(x_{<p}))\,p^{-e}$ **with equality** (zero Lorentz–Tchen or moment-bound relaxation).
   - Pure random-nonzero avoid-$0$ ($K = 0$) reaches `[0.9848, 0.9898]` ($\delta_3 = 0, \delta_{p \ge 5} = 0.40$), `[0.9895, 0.9942]` (uniform $\delta = 0.35$), and `[1.0184, 1.0217] > 1` ($\delta_3 = 0, \delta_{p \ge 5} = 0.35$), while dipping to `[0.8512, 0.8669]` under instance-optimal $\delta_p \in [0, 1/2]$.
   - Reserving just $K = 6$ disjoint small-modulus slots per prime drives even the **adversarially instance-optimal** infimum $\inf_{\delta_p \in [0, 1/2]} \sum_{p \le 10^5} \mu_p(B_p)$ strictly above `1`: `[1.0264, 1.0395]` at $K = 6$, `[1.0831, 1.0909]` at $K = 8$, and `[1.1273, 1.1348]` at $K = 12$ (and `[1.4335, 1.4415]` for the capped-linear envelope).
   - Exact untruncated trajectory verification ($N = 50{,}000$) of the explicit $p$-smooth disjoint-slot family $\mathcal{M}_p$ confirms $\sum_{p \le 10^5} \mu_p(B_p) > 1$ across all six tested schedules (`1.0339 ± 0.0337` to `1.1819 ± 0.1002`).

## One-Command Reproduction

Requires only a C++17 compiler (`g++`) and Python 3 (standard library only; zero third-party packages; completes in ~2 minutes):

```bash
python3 scripts/verify_all.py
```

To verify the assertions against the archived JSON output without recompiling:

```bash
python3 scripts/verify_all.py --check-only
```

## Repository Structure

- `src/bbmst_barrier_verify.cpp` — Standalone zero-dependency C++17 implementation of Suites 1, 2, and 3.
- `scripts/verify_all.py` — Build/run driver and automated assertion verifier (Python 3 stdlib).
- `data/verification_results.json` — Machine-readable live verification output from `bbmst_barrier_verify`.
- `paper/paper.tex` & `paper/paper.pdf` — 9-page technical note with self-contained proofs and full tables.
- `.github/workflows/verify.yml` — Automated CI workflow verifying compilation, live execution, and all 34 assertions.

## Provenance and AI-Assistance Disclosure

AI-assisted coding and mathematical reasoning tools assisted with C++17 implementation, dynamic-programming engineering, parameter exploration, and manuscript drafting under the direction and review of Chucheng Xiang. All mathematical claims rest on the self-contained proofs in `paper/paper.pdf` and deterministic live execution of `src/bbmst_barrier_verify.cpp`.

## License

MIT License (see [`LICENSE`](LICENSE)).
