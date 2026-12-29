# The Hardy Constant of Simply Connected Proper Planar Domains Has Lower Bound 3/40, Improving Ancona's 1/16

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/FSGSL.HTWDH  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25679807  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25679806

## Abstract

We raise Ancona's universal lower bound for the distance-to-boundary Hardy constant of simply connected proper planar domains from 1/16 to 3/40. No boundedness or boundary regularity is assumed. This narrows the interval in Problem 1 of Barbatis's review. We use the area theorem for univalent functions to control the divergence of a vector field built from the conformal radius. A second correction to the hyperbolic Hardy field cancels a first derivative term.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_planar_hardy_constant/tree/main/lean

Complete formalization for version 1 of the paper: Lean proves Theorem 1.1 (`PlanarHardy.theorem_1_1`) and a sequence form of the `H_0^1(Ω)` remark that follows it (`PlanarHardy.theorem_1_1_sobolev`) in 2 comparison statements (2 direct, 0 conditional) unconditionally from Mathlib using only Lean's three standard axioms, verified against their stated Lean declarations with `lake comparator` and independently checked with `nanoda`. No step of the proof of Theorem 1.1 is assumed, no external literature result is assumed, no custom Lean axiom is declared, and no external computer check is used. In `PlanarHardy.theorem_1_1_sobolev`, the approximating sequence in `C_c^∞(Ω)` and its Dirichlet-energy limit `E` are hypotheses; defining `H_0^1(Ω)` and identifying `E` with the energy of `u` lie outside this proof. See [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for exact statements, hypotheses, and verification instructions.

Theorem numbers as in version 1 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_planar_hardy_constant/

## Contents

- `paper/planar_hardy_constant_v1.pdf`: the paper (v1, 4 pages).
- `paper/planar_hardy_constant_v1.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `LICENSE`, `NOTICE`, `licenses/`: repository license terms and Apache-2.0 attribution notices for reused files.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.
- Earlier reused and adapted files under the Apache License, Version 2.0 retain their original license terms; see [`NOTICE`](NOTICE) and [`licenses/Apache-2.0.txt`](licenses/Apache-2.0.txt).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_planar_hardy_constant/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_planar_hardy_constant/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 08:25:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981815** (`2026-12-27 08:49:48 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_planar_hardy_constant/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_planar_hardy_constant/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (31 files: lean/) | RFC 3161 (DigiCert): `2026-12-29 16:15:08 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 16:15 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
