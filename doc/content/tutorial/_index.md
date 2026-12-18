---
title: "Tutorial"
weight: 1
---

This tutorial introduces Kind 2 through three examples: a thermostat, a
message queue, and an asynchronous protocol.
For each example, we start from a high-level sketch of a Lucent model and expected properties, 
which we iteratively refine to produce a concrete model. 
Once the model is complete, 
we run Kind 2 and use its results to inform further refinements.

We assume some programming experience, but no prior knowledge of Lucent,
Lustre, or model checking. Language constructs are introduced as they arise,
with links to [A Lucent Primer]({{< relref "/lucent-primer" >}}) for more detail.

The examples build on one another, so we recommend reading them in order.

| Example | Topics |
|---|---|
| [A thermostat]({{< relref "/tutorial/thermostat" >}}) | Streams, counterexamples, induction, and reachability |
| [A list-based queue]({{< relref "/tutorial/message-queue" >}}) | Algebraic datatypes, recursion, polymorphism, refinement types, lemmas, and contracts |
| [An asynchronous protocol]({{< relref "/tutorial/byzantine-agreement" >}}) (planned) | Scheduling, local clocks, nondeterministic choice, and bounded delivery |

## Getting started

You will need Kind 2 and an SMT solver. The
[VS Code extension]({{< relref "/#vs-code-extension" >}}) includes both.
Alternatively, install a
[prebuilt binary](https://github.com/kind2-mc/kind2/releases/latest/)
and [Z3](https://github.com/Z3Prover/z3). See
[Required Software]({{< relref "/#required-software" >}}) for other installation
options and supported solvers.

The [Kind 2 web interface](https://kind.cs.uiowa.edu/app/) also lets you run
models in a browser without installing anything.

We recommend that you follow along and build the models yourself.
Completed versions of the models can be found in `examples/tutorial` in the Kind 2 repository.

## Running Kind 2

A Lucent model is a text file, usually with a `.lus` extension. To analyze one,
pass its filename to Kind 2. For a file named `thermostat.lus` in the current working directory:

```bash
kind2 ./thermostat.lus
```

Kind 2 reports the result for each property and prints a summary at the end.
