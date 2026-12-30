# Distribution notes

## Project files

Copyright (c) 2026 Academia Sinica

Author · Tsung-Hsi Tsai

The [MIT License](LICENSE) covers the project's own Lean source files, original project configuration and accompanying documentation. This distribution accompanies [Paper A](https://www.alphaxiv.org/abs/2612.stationary-states-quantum-gibbs-samplers-infinite-lattice) and [Paper B](https://www.alphaxiv.org/abs/2612.stationary-states-quantum-gibbs-samplers-low-dimensions). The papers are published separately and retain their own publication terms.

## Toolchain and dependencies

[lean-toolchain](lean-toolchain) selects Lean 4.28.0. The [Lake project file](lakefile.toml) requires mathlib4 at revision `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The [project manifest](lake-manifest.json) records the source URLs and exact revisions for mathlib and its eight transitive dependencies.

The manifest belongs to `StationaryStates`. It contains dependency metadata, including inherited package pins. The project licence does not relicense any third-party material. A copy of the [Apache License 2.0](third-party/mathlib/LICENSE.txt) is included for reference in connection with mathlib and its configuration data.

The Lean toolchain, mathlib and the other packages are obtained separately under their respective licences. This archive contains no upstream library sources, compiled libraries or toolchain binaries.
