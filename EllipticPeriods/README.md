# A single moving point on a fixed non-CM elliptic curve

**Prior work and scope.** Dave Goel's 13 December 2026 preprints already claim a more general result. In particular, Theorem 1.1 of [*Abelian Lindemann–Weierstrass, Elliptic Four Exponentials, and Split Semi-Abelian Schanuel Are True*](https://hexagonmath.org/pdf/2612.01642v1#page=3) specializes to the proposed bound below with $A=X=E$, a non-torsion point, and no toric variables. The predicted dimension is $4+2=6$. The second-kind coordinates are discussed on pp. 15–16. See also [*Uniform Subgroup Transfer*](https://hexagonmath.org/pdf/2612.01622v1#page=4), Theorem 1.1 and Proposition 5.4, and [the arbitrary-lattice preprint](https://hexagonmath.org/pdf/2612.01656v1#page=3). We credit Goel for these earlier claims. We have not independently verified his proofs.

This is a **candidate simplification for one point**, with no claim of priority for the result or novelty for the individual techniques. It uses the [OpenAI period estimates](https://github.com/openai/math/blob/main/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex) as external inputs. The argument and code were developed with AI assistance. The proposed application has not been fully formalized or independently certified.

## What changes in this special case

- For a transcendental endpoint, prescribe its x-coordinate in the approximation. The proposed degree argument keeps the arithmetic image of finite index in the full affine group. In §5A a six-variable Newton grid bounds the index of the integral evaluation module directly.
- With the full group, the jet estimate uses the whole polynomial space. The dimension count in §§4–6 aims to avoid the moving-subgroup transfer and graph-closure arguments used for the general problem. This does not give a replacement for Goel's general theorem.
- For an algebraic non-torsion endpoint, §2 uses a separate Kummer argument and the fixed-point period orbit bound. Neither branch treats arbitrary mixed motives.

[Detailed derivation in Chinese](derivation.md) · [Goel's transfer formalization](https://github.com/david44hello/paper_uniform-subgroup-transfer-abelian-elliptic/tree/v2/lean) · [Goel's semi-abelian formalization](https://github.com/david44hello/paper_abelian-lindemann-weierstrass-semi-abelian-schanuel/tree/v2/lean)

## Lean verification boundary

The four standalone files were checked with Lean 4.35.0. They are separate from the root YMLean build. From this directory run the following in a POSIX shell with the repository toolchain.

```sh
lean PeriodRank.lean
lean Newton.lean
lean -o EllipticOrbit.olean EllipticOrbit.lean
LEAN_PATH=. lean Direct.lean
```

| File | Checked implication | Still required for the proposed application |
| --- | --- | --- |
| [PeriodRank](PeriodRank.lean) | Dimension bound from jet counts and a uniform mean bound | Construct the geometric filtration and prove those bounds |
| [EllipticOrbit](EllipticOrbit.lean) and [Direct](Direct.lean) | Polynomial detection under explicit group-action assumptions | Verify the elliptic Galois action, density and translations |
| [Newton](Newton.lean) | Grid determinant and growth under stated hypotheses | Identify the integral lattice, prove the subgroup inclusion and actual index divisibility |

These files do not import the OpenAI library. In particular, the [PointingSpread interface](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/ArithmeticOrbits/WeightedSpread.lean) is a proposition to establish and instantiate. A successful run of these files does not prove the elliptic Schanuel conjecture.
