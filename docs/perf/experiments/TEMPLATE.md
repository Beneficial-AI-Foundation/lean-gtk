# Experiment <id> — <short title>

Follow the [experiment protocol](../protocol.md). Replace angle-bracketed
fields with evidence and mark unavailable evidence explicitly.

## Prediction before measurement

- Date and author — <date, name>
- Bottleneck and proposed mechanism — <profile evidence and proposed change>
- Primary scene and metric — <metric, expected gain, reason>
- Workload — <inputs, seed, warm-up, sample count, aggregation>
- Schedule — <at least ten interleaved rounds, order and stopping rule>

## Reproduction

- Shared commit — <full commit and clean working tree evidence>
- Machine — <OS, CPU, cores, power policy, memory, display, renderer>
- Toolchain — <Lean, Lake, native compiler, flags and assets>
- Arm selection — <explain how each binary selects its implementation>

```sh
<build reference>
<build candidate>
<verify arm selection, proofs and goldens>
<run paired scenes>
<sample all threads with gdb separately>
scripts/perf-gate.sh --pairs <paired CSV path>
```

## Correctness and isolation

- Property — <P-1 through P-6 IDs, checked Lean theorem names and results>
- CPU goldens — <byte comparison for each arm, differences and artifact paths>
- Differential checks — <seeds, traces, result and any minimized failure>
- For 19.7 only — <explicit opt-in, verified CPU comparator, clean default
  build/test/gate isolation, native tests, ASan and UBSan results>

## Measurements

- Raw observations — <paired CSV, frame samples, actual order and interruptions>
- Profiles — <all-thread sampling commands, interval, counts and ranked stacks>
- Gate — <exit code and complete output or link>

Report every metric in the [protocol table](../protocol.md#collect-paired-observations).
Positive change means worse performance. Include the units in each metric name.

| Metric | Reference median [95% interval] | Candidate median [95% interval] | Regression % | Target met? |
|---|---|---|---|---|
| <metric> | <value and bounds> | <value and bounds> | <signed change> | <yes/no> |

## Verdict

- Observed gain and explanation — <compare with prediction and profiles>
- Worst other regression — <scene, metric and change, including idle checks>
- Decision — <admit, revert, inconclusive or retain as opt-in only>
- Follow-up — <revert commit if applicable, evidence gaps, Decisions entry>

Preserve this record for negative results. Task 19.7 requires a further
Decisions entry before any default adoption.
