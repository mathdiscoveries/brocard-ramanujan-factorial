# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact zero-float computation and verification script for brocard-ramanujan-factorial. | Sections 1, 3, 4, 5, 8 | 10 s |
| `paper/figures/make_figures.py` | Generate publication-grade 300-DPI figures for brocard-ramanujan-factorial. | Section 8 | 3 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

These files belong to the edition 2026-12-14-v6 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `inputs/lean/receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `e628b32e8e718863ec4757cedf6d25f627f170f063eeac11b918790013fa1b42`; of this copy: `7ed0ccddcfcecfe77e316986425eac8066113cd24f5b935a93265da771ab3cf1`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `920a76ea0aca21761d9bfac6b28490cf56f71df4a06ddb2097687d1d162a64f3`; of this copy: `5baea3523574acdfe01e7fcd9e974c8f4177ea56a8770523a4ae70375a5630aa`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
- `receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `fec8416d268f5f99954941f8eac84114db2705b52ee032022eedaf1c484215ee`; of this copy: `7ed0ccddcfcecfe77e316986425eac8066113cd24f5b935a93265da771ab3cf1`.
