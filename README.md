# Additive near-MDS codes versus dually almost-MDS codes

Lean 4 proof by Matthew Fong (Tonbridge School, Tonbridge, UK), December 2026. The proof was found with AI assistance (Claude and GPT) and checked in Lean. No human referee has checked the result.

**Source.** The question of [arXiv:2612.27234](https://arxiv.org/abs/2612.27234) on when the maximum length of additive dually-AMDS codes is smaller than that of additive NMDS codes, for dimension k = m + r with 0 < r < m.

If r divides m, the NMDS maximum equals the counting bound B = ⌊2(q^k−1)/(q^r−1)⌋ and the dually-AMDS maximum is strictly smaller (equal to B − q exactly when r = 1); over the two-element subfield the same holds when r > 1 divides m + 1, while for r ≥ 3 and m ≡ 1 (mod r) the two maxima coincide at B − 2 (`P056.main_theorem`). Partial result: other parameters, and k ≥ 2m, remain open.

## What is checked

Every push runs [`.github/workflows/lean.yml`](.github/workflows/lean.yml), which builds `Problems/P056.lean` against a pinned Mathlib, confirms that the files contain no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe` or `opaque`, checks that `P056.main_theorem` use only `propext`, `Classical.choice` and `Quot.sound`, and re-checks the compiled proofs with `leanchecker`.

## Build it yourself

```bash
git clone https://github.com/matthewfongappdev-lgtm/additive-nmds-dually-amds
cd additive-nmds-dually-amds
lake exe cache get
lake build
bash scripts/check.sh
```

Lean `v4.37.0-rc2`, Mathlib commit `bdc725ffaa1df8a7d6e06c6ea92c75b5b98ffe96`.

## How the result was found

The result was found with an automated pipeline in which large language models (OpenAI GPT and Anthropic Claude models) proposed problems, wrote proofs, reviewed each other's work and produced this Lean formalisation. The author designed the pipeline, selected the problems and made all judgement calls. No result relies on trusting a model: the theorems are machine-checked.
