# Prize-Collecting TSP at and below Three Halves

**Morteza Alimi · University of Augsburg**

This Lean 4 project proves a deterministic polynomial-time 3/2-approximation for the prize-collecting traveling salesman problem. One returned walk competes with every feasible real point of the degree-free cut relaxation. Both strict results explicitly assume an ordinary metric TSP rounding algorithm with a polynomial bit-time guarantee.

For the vertex results, read [Challenge.lean](Challenge.lean) and [Solution.lean](Solution.lean). For the extended results, read [PaperV13.lean](PCTSP/PaperV13.lean).

## What Lean proves

The theorem names below are relative to `PCTSP`. Each approximation guarantee and its bit-time bound refer to the same algorithm. Numbers in module names are part of the proof’s import structure.

| Theorem | Guarantee | Hypotheses beyond valid input data |
| --- | --- | --- |
| `PaperV13.three_halves` | One rooted walk of cost at most 3/2 times **each** feasible real cut-LP value and each integral comparator | None |
| `RuntimeMixed.uniform_plus` | Mixed vertex and edge penalties, factor 3/2 + κ | Any fixed positive rational κ |
| `PaperV13.transfer` | Vertex PCTSP at 3/2 − ε³/16. Mixed PCTSP, multi-path, ordered and Φ-TSP at 3/2 − ε³/24 | Rational 0 < ε ≤ 1/2 and the timed metric-TSP rounder below |
| `PaperV13.at_kko` | The five strict guarantees with ε = 10⁻³⁶, giving savings 10⁻¹⁰⁸/16 and 10⁻¹⁰⁸/24 | The same rounder hypotheses at that parameter |

The vertex and mixed results apply to valid connected graph inputs, with rational costs and penalties. Both compare with all feasible real LP points and all integral walks. The three routing guarantees are relative to integral solutions in a metric. A bound on the number of pairs, ordered vertices including the root, or interface vertices is fixed before the choice of machine. The Φ interface is nonempty, its odd set is an even-cardinality subset, and its groups lie within the interface.

### Exact boundary of the strict result

[GivenOptimalCorrect](PCTSP/RuntimeSubtourRoundV11.lean) asks a deterministic ordinary metric-TSP rounder to produce a tour of length at most (3/2 − ε) times the value of a supplied optimal rational subtour point. Its input consists of the metric matrix and that point. The second premise gives a polynomial bit-time bound for this same function on the stated encodings. Lean supplies the LP optimization and the subsequent reductions. The existence of such a rounder at the KKO parameter relies on the result of Karlin, Klein and Oveis Gharan outside this formalization. Both premises remain visible in `PaperV13.at_kko`.

[RoutingMultiV13.lean](PCTSP/RoutingMultiV13.lean) proves `RoutingReduction.Tape.multi_transfer`, which discharges the earlier `RuntimeOrdered.LiMultiTransfer` interface internally. [RoutingPatternTapeV13.lean](PCTSP/RoutingPatternTapeV13.lean) proves that the encoded pattern test is correct and polynomial for a fixed bound. [RoutingPhiTimeV13.lean](PCTSP/RoutingPhiTimeV13.lean) proves coverage by bounded refinements, feasibility of the returned routes, their approximation bound including penalties, and polynomial running time.

For the projected discounted-join algorithm see [RuntimeProjectedMainV13.lean](PCTSP/RuntimeProjectedMainV13.lean), especially `standalone` and `counted_three_halves`. The latter includes a graph-size bound on counted work for the compressed implementation.

## Statement comparison

The three targets in [comparator.json](comparator.json) are `PCTSP.Challenge.three_halves`, `PCTSP.Challenge.transfer` and `PCTSP.Challenge.at_kko`. They concern vertex PCTSP. The full project also contains the mixed and fixed-terminal extensions in the table above.

[Challenge.lean](Challenge.lean) specifies the input, edge-by-edge output, cut relaxation, cost, machine semantics and metric TSP premise using only Mathlib and Cslib. Its three intentional `sorry` declarations mark the statements for comparison. [Solution.lean](Solution.lean) declares the same definitions in a separate module, proves their correspondence with the implementation and obtains the targets from the manuscript theorems. Neither the implementation nor the proof imports the challenge. Compile the two sides separately.

A legal route may be empty, revisit a vertex or use parallel edges. A visit avoids the corresponding penalty. On a well-formed connected input the output must encode the route, its visited vertices and the number of traversals of every edge. The running-time bound applies to the whole encoded function, including inputs outside the promise. Costs and penalties use binary rationals. The graph and output labels use unary codes.

## Verification

The [local verification record](verification/checks/README.md) covers the project build, the audit and kernel replay of 17,603 declarations, and the separate three-theorem comparison with Lean, Con-Ron and NanoDa. It describes the local dependency setup and the limits of these checks.

Use the pinned Lean toolchain and [Lake manifest](lake-manifest.json). From the repository root, verify the checksums with GNU coreutils and run the local checks.

```sh
sha256sum -c SHA256SUMS
./verify.sh
```

For the independent comparison, start in a separate fresh checkout on Linux as an unprivileged user with bubblewrap available.

```sh
lake comparator --config comparator.json
```

[Audit.lean](Audit.lean) imports the implementation modules with full access to proof bodies, checks the axiom set of every safe logical declaration, and traces the dependencies of each result. [Replay.lean](Replay.lean) asks the Lean kernel to check the stored project declarations again in an environment initialized with the external libraries. [Examples.lean](Examples.lean) preserves five regression tests for the linear solver.

The [formalization metadata](formalization.yaml) records the scope, hypotheses and use of AI assistance. [CITATION.cff](CITATION.cff) provides citation metadata for the Lean project.

## Provenance and license

The 109 files in `Uniform/Frontier` come directly from the [public WTAP formalization](https://github.com/Alimi-Moemke-Research/wtap-lean/tree/6df0fc79ac653f3561065491e1ebe4af4421e2c4/Uniform/Frontier). The [source manifest](wtap_source_manifest.json) records the revision and the Git blob ID of each file. See [NOTICE](NOTICE) for attribution and [LICENSE](LICENSE) for Apache 2.0.
