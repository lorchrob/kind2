---
title: "An Asynchronous Protocol"
weight: 3
---

**TODO** Show how to model an asynchronous protocol in Lucent. Start with
a sketch of a sender, a receiver, and a channel. List the expected
properties separately.

## Modeling asynchrony

- Treat each step of the synchronous model as a scheduling decision.
  Start with an enumeration that selects one component per step. Allow
  components to run together by giving each its own Boolean input.
- Put the receiver node call in a `when` branch so its state advances only
  when scheduled. Show how it can miss a message sent while it is idle.
  Use a `frame` block to keep the message in the channel until accepted.
- Check that no message is delivered twice. Then use a ghost counter to
  check delivery within a fixed number of global steps. Use a counterexample
  where the receiver never runs to motivate assumptions about scheduling
  and channel delay.

## Language features to highlight

- **`any` vs. `choose`.** Use `any` when the channel may delay a message
  on one turn and deliver it on the next under identical conditions. Use
  `choose` to model an unspecified policy that makes the same decision
  whenever its inputs are the same.
- **`pre` vs. `last`.** Inside a `when` branch in a `frame` block, use
  `pre x` for the value of `x` the last time the branch ran and `last x`
  for its value one global step ago. Trace both across a few skipped turns.
- **Where should the `restart` go?** Put it inside the `when` branch if the
  receiver samples resets only when scheduled. Wrap the entire `when`
  expression if a reset must also take effect while the receiver is idle.
