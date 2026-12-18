---
title: "A Thermostat"
weight: 1
---

First, we aim to model a thermostat that 
turns a heater on when a room is too cold and off when it is too warm. 
To avoid frequent switching, we also require a minimum *dwell time*: the
heater must remain in its current state for at least some specified minimum amount of time  
before switching again. 

## Sketching the model

We begin with a high-level sketch of the model using Lustre comments. 
Each line beginning with `--` is a single-line comment.
Notice that our sketch outlines two core components: 
the *model*, which describes the behavior of the system under analysis, and 
the *expected properties*, which are statements we expect to be true of the model at all times.

```lustre
-- Model:
-- A thermometer component that reads as input the room temperature and
-- produces a binary output denoting whether or not to request heat from
-- a heater.
-- Heat should be requested if the input temperature is below a
-- predefined threshold LO.
-- Analogously, no heat should be requested if the input temperature is
-- above another predefined threshold HI, with HI > LO.
-- Between those thresholds, we should maintain the previous value of
-- the binary output.
-- Initially, no heat is requested. 
-- After switching the requested heat in either direction, we must
-- maintain the new output for at least DWELL steps, where DWELL is a
-- given positive integer.

-- Expected properties:
-- The requested heat never switches twice within DWELL steps.
-- The requested heat can switch for some temperature sequence.
```

We will iteratively refine the model, 
filling in Lucent code corresponding to the comments above. 

### Defining global constants 

The sketch names three system-level parameters: 
the lower temperature threshold `LO`, 
the upper temperature threshold `HI`, 
and the dwell time `DWELL`. 
To capture this in the model, we can use *global constants*,
which can be referenced globally throughout the model. 
As the name suggests, a constant keeps the same value
throughout an execution.

{{< callout >}}
**Concrete vs. symbolic constants**

Giving the constants concrete values can make verification easier, but
the proof applies only to those settings. If we leave the constants
symbolic and require `HI > LO` and `DWELL > 0`, a single proof of the
dwell time property covers every setting that satisfies those constraints.

It often helps to verify the model with concrete values first, then
make the constants symbolic and check the properties again.
{{< /callout >}}

For this example, we use concrete values so that we can follow the
thermostat's behavior step by step.

```lustre
-- Declare global constants LO, HI, and DWELL
const LO: real = 18.0;
const HI: real = 22.0;
const DWELL: int = 3;

-- Model:
-- A thermometer component that reads as input the room temperature and
-- produces a binary output denoting whether or not to request heat from
-- a heater.
-- Heat should be requested if the input temperature is below a
-- predefined threshold LO.
-- Analogously, no heat should be requested if the input temperature is
-- above another predefined threshold HI, with HI > LO.
-- Between those thresholds, we should maintain the previous value of
-- the binary output.
-- Initially, no heat is requested. 
-- After switching the requested heat in either direction, we must
-- maintain the new output for at least DWELL steps, where DWELL is a
-- given positive integer.

-- Expected properties:
-- The requested heat never switches twice within DWELL steps.
-- The requested heat can switch for some temperature sequence.
```

The temperature thresholds are `real`-valued, while the number of steps has type `int`. 

### Defining the system interface 

The basic unit of computation in Lucent is called a **node**. 
Like functions, nodes compute outputs from inputs. 
Below, we define a Lucent node `Thermostat` to model the thermostat, 
and we give it an input variable `temp` modeling the input temperature measured from the room 
and a Boolean output variable `heat`, where a value of `true` conceptually corresponds to heat being requested and a value of 
`false` conceptually corresponds to heat not being requested. 
The inputs and outputs of a node, along with their types, comprise the **interface** of the node.

```lustre
-- Declare global constants LO, HI, and DWELL
const LO: real = 18.0;
const HI: real = 22.0;
const DWELL: int = 3;

-- Model:

-- A thermometer component that reads as input the room temperature and
-- produces a binary output denoting whether or not to request heat from
-- a heater.
node Thermostat(temp: real) returns (heat: bool);
let 
  -- Heat should be requested if the input temperature is below a
  -- predefined threshold LO.
  -- Analogously, no heat should be requested if the input temperature is
  -- above another predefined threshold HI, with HI > LO.
  -- Between those thresholds, we should maintain the previous value of
  -- the binary output.
  -- Initially, no heat is requested. 
  -- After switching the requested heat in either direction, we must
  -- maintain the new output for at least DWELL steps, where DWELL is a
  -- given positive integer.
  -- placeholder definition of heat setting it to an arbitrary value
  heat = any@<bool>;

  -- Expected properties:
  -- The requested heat never switches twice within DWELL steps.
  -- The requested heat can switch for some temperature sequence.
tel
```

In Lucent, we model systems that continually interact with their environment. 
For example, the `Thermostat` node above does not simply take a single temperature as input 
and produce a single heat request Boolean value as output.
Instead, it continually reads new temperature values as input from the environment and incrementally computes the value 
of its `heat` output in response to these inputs.
These computations occur in discrete timesteps according to an abstract global clock.
For example, the Lucent equation `z = x + 2*y` states that at every timestep, 
the current value of `z` equals the current value of `x` plus twice the current value of `y`. 
Hence, the `Thermostat` node above reads a `temp` value as input and produces a `heat` value 
as output at every timestep; currently, `heat` is set to an arbitrary Boolean value at every timestep as a placeholder definition.

The equations defining a Lustre node go between the keywords `let` and `tel`. 
See [Lucent Nodes]({{< relref "/lucent-primer#lucent-nodes" >}}) for more information about nodes.

### Declaring the local variables

To compute the `heat` output, it is useful to introduce helper variables to store 
intermediate values. 
We use a Boolean variable `want` to capture the heater state (whether or not the room 
wants heat), an integer variable `hold` that helps prevent switching the output too quickly, 
and an integer variable `since` that tracks the number of timesteps spent in the current state.
Local variables are introduced with the `var` keyword 
after the node interface but before the node's body. 

```lustre
-- Declare global constants LO, HI, and DWELL
const LO: real = 18.0;
const HI: real = 22.0;
const DWELL: int = 3;

-- Model:

-- A thermometer component that reads as input the room temperature and
-- produces a binary output denoting whether or not to request heat from
-- a heater.
node Thermostat(temp: real) returns (heat: bool);
  var want: bool;
      hold: int;
      since: int;
let 
  -- Heat should be requested if the input temperature is below a
  -- predefined threshold LO.
  -- Analogously, no heat should be requested if the input temperature is
  -- above another predefined threshold HI, with HI > LO.
  -- Between those thresholds, we should maintain the previous value of
  -- the binary output.
  -- Initially, no heat is requested. 
  -- After switching the requested heat in either direction, we must
  -- maintain the new output for at least DWELL steps, where DWELL is a
  -- given positive integer.

  -- local variables with placeholder definitions
  want = any@<bool>; 
  hold = any@<int>;
  since = any@<int>;

  -- output variable with placeholder definition
  heat = any@<bool>; 

  -- Expected properties:
  -- The requested heat never switches twice within DWELL steps.
  -- The requested heat can switch for some temperature sequence.
tel
```

## Defining the Local and Output Variables 

### Defining the requested heater state

First, we define the `want` variable, which intuitively encodes 
whether or not the room wants more heat. 
We have three cases to consider: 
(1) the room's temperature is less than `LO`, 
(2) the room's temperature is above `HI`, and 
(3) the room's temperature is between `LO` and `HI`. 
In the first case, we want `want` to be true, as the room's temperature is 
below the desired range; 
in the second, we are above the desired range and hence `want` should be false. 
In the third case, we defer to the previous value of the `heat` output.
We can encode all these cases with a nested conditional expression as follows:

```lustre
want = if temp < LO then true
       else if temp > HI then false
       else (false -> pre heat);
```

We use `pre heat` to refer to the value of `heat` at the previous timestep. 
At step 0 there is no previous timestep, so `->` supplies an initial value, here `false`: 
at a comfortable initial temperature we do not request heat. Without that
initialization `pre heat` would be **underspecified** at step 0, and Kind 2
would consider every Boolean value possible there. See
[Temporal Operators]({{< relref "/lucent-primer#temporal-operators" >}}).

Below, we give an example execution of the system according with the above definition of
`want`. T and F stand for the Boolean values `true` and `false`. 
Each row is shaded by the role its stream plays:
<span class="k2-key k2-const">constants</span>,
<span class="k2-key k2-in">inputs</span>,
<span class="k2-key k2-out">outputs</span>, and
<span class="k2-key k2-loc">locals, with the subexpressions of their definitions</span>.
There are several things to notice. 
First, each stream is an infinite sequence of values. 
Constants (e.g. `LO` and `HI`) are streams that repeat the same value at every timestep. 
`heat` has not been defined yet, so it's stream is comprised of arbitrary Boolean values. 
At every timestep, the value of `pre heat` is equal to the value of `heat` at the previous timestep.
This expression is undefined initially, which we encode with the question mark; 
the expression `false -> pre heat` is the same but supplies `false` initially. 

<style>
.k2-trace table { border-collapse: collapse; margin: 1rem 0; font-size: .95em; }
.k2-trace th, .k2-trace td { padding: .3rem .6rem; text-align: center; border: 0; }
.k2-trace th:first-child, .k2-trace td:first-child { text-align: left; white-space: nowrap; }
.k2-trace thead th { border-bottom: 1px solid #b9bec7; font-weight: 600; }
.k2-trace tr.k2-const td { background: #fdf3e3; box-shadow: inset 3px 0 0 #d99b2b; }
.k2-trace tr.k2-in    td { background: #e8f1fc; box-shadow: inset 3px 0 0 #2f6fb5; }
.k2-trace tr.k2-out   td { background: #e9f6ed; box-shadow: inset 3px 0 0 #2f8f55; }
.k2-trace tr.k2-loc   td { background: #f4eefc; box-shadow: inset 3px 0 0 #7a4fbf; }
.k2-key { padding: .05rem .35rem; border-radius: 3px; white-space: nowrap; }
.k2-key.k2-const { background: #fdf3e3; box-shadow: inset 3px 0 0 #d99b2b; }
.k2-key.k2-in    { background: #e8f1fc; box-shadow: inset 3px 0 0 #2f6fb5; }
.k2-key.k2-out   { background: #e9f6ed; box-shadow: inset 3px 0 0 #2f8f55; }
.k2-key.k2-loc   { background: #f4eefc; box-shadow: inset 3px 0 0 #7a4fbf; }
.dark .k2-trace thead th { border-bottom-color: #4a515c; }
.dark .k2-trace tr.k2-const td, .dark .k2-key.k2-const { background: #3b2e18; box-shadow: inset 3px 0 0 #e0a93f; }
.dark .k2-trace tr.k2-in    td, .dark .k2-key.k2-in    { background: #16304f; box-shadow: inset 3px 0 0 #5b9bdd; }
.dark .k2-trace tr.k2-out   td, .dark .k2-key.k2-out   { background: #143b26; box-shadow: inset 3px 0 0 #4fb47a; }
.dark .k2-trace tr.k2-loc   td, .dark .k2-key.k2-loc   { background: #2b2340; box-shadow: inset 3px 0 0 #a383dd; }
</style>

<div class="k2-trace">
<table>
<thead>
<tr><th><em>n</em></th><th>0</th><th>1</th><th>2</th><th>3</th><th>4</th><th>5</th><th>6</th><th>7</th><th></th></tr>
</thead>
<tbody>
<tr class="k2-const"><td><code>LO</code></td><td>18</td><td>18</td><td>18</td><td>18</td><td>18</td><td>18</td><td>18</td><td>18</td><td>…</td></tr>
<tr class="k2-const"><td><code>HI</code></td><td>22</td><td>22</td><td>22</td><td>22</td><td>22</td><td>22</td><td>22</td><td>22</td><td>…</td></tr>
<tr class="k2-const"><td><code>false</code></td><td>F</td><td>F</td><td>F</td><td>F</td><td>F</td><td>F</td><td>F</td><td>F</td><td>…</td></tr>
<tr class="k2-in"><td><code>temp</code></td><td>20</td><td>17</td><td>19</td><td>21</td><td>23</td><td>21</td><td>16</td><td>20</td><td>…</td></tr>
<tr class="k2-out"><td><code>heat</code></td><td>F</td><td>T</td><td>T</td><td>T</td><td>T</td><td>T</td><td>T</td><td>T</td><td>…</td></tr>
<tr class="k2-loc"><td><code>pre heat</code></td><td>?</td><td>F</td><td>T</td><td>T</td><td>T</td><td>T</td><td>T</td><td>T</td><td>…</td></tr>
<tr class="k2-loc"><td><code>false -&gt; pre heat</code></td><td>F</td><td>F</td><td>T</td><td>T</td><td>T</td><td>T</td><td>T</td><td>T</td><td>…</td></tr>
<tr class="k2-loc"><td><code>temp &lt; LO</code></td><td>F</td><td>T</td><td>F</td><td>F</td><td>F</td><td>F</td><td>T</td><td>F</td><td>…</td></tr>
<tr class="k2-loc"><td><code>temp &gt; HI</code></td><td>F</td><td>F</td><td>F</td><td>F</td><td>T</td><td>F</td><td>F</td><td>F</td><td>…</td></tr>
<tr class="k2-loc"><td><code>want</code></td><td>F</td><td>T</td><td>T</td><td>T</td><td>F</td><td>T</td><td>T</td><td>T</td><td>…</td></tr>
</tbody>
</table>
</div>

```lustre
-- Declare global constants LO, HI, and DWELL
const LO: real = 18.0;
const HI: real = 22.0;
const DWELL: int = 3;

-- Model:

-- A thermometer component that reads as input the room temperature and
-- produces a binary output denoting whether or not to request heat from
-- a heater.
node Thermostat(temp: real) returns (heat: bool);
  var want: bool;
      hold: int;
      since: int;
let 
  -- Heat should be requested if the input temperature is below a
  -- predefined threshold LO.
  -- Analogously, no heat should be requested if the input temperature is
  -- above another predefined threshold HI, with HI > LO.
  -- Between those thresholds, we should maintain the previous value of
  -- the binary output.
  want = if temp < LO then true
         else if temp > HI then false
         else (false -> pre heat);

  -- Count down the steps remaining before the heater may switch again.
  hold = any@<int>;

  -- Track the number of timesteps spent in the current state.
  since = any@<int>;

  -- Initially, no heat is requested. Afterwards, maintain the current
  -- request while a countdown is in progress, and otherwise follow want.
  heat = any@<bool>;

  -- Expected properties:
  -- The requested heat never switches twice within DWELL steps.
  -- The requested heat can switch for some temperature sequence.
tel
```

### Defining the hold countdown

After switching the requested heat in either direction, we must maintain the new output for at least DWELL steps,
where `DWELL` is a given positive integer.
To encode this, we define variable `hold` which defines the number of steps we must maintain the previous 
`heat` output before we are allowed to change it:

```lustre
hold = 0 -> (if heat <> pre heat then DWELL
             else if pre hold > 0 then pre hold - 1 else 0);
```

The conditional expression encodes that upon a change to the `heat` output 
(`heat <> pre heat`, where `<>` is disequality), 
we reset the `hold` counter to `DWELL`. 
Otherwise, we decrement the `hold` counter until reaching zero.
The initial value `0` because the `heat` value is free to change initially.

This equation refers to `heat`, which we have not defined yet; 
that is, we set `heat` to an arbitrary value with an equation *after* defining `hold`.
This is perfectly legal, as the equations in
a node body are not executed in the order they are written; 
they are
declarative constraints, and their order is immaterial. 
For example, one can write the two equations `x = y + 1; y = 2;` 
in either order, and both orderings have the same meaning.

Below we report an execution illustrating the definition of `hold`:

<div class="k2-trace">
<table>
<thead>
<tr><th><em>n</em></th><th>0</th><th>1</th><th>2</th><th>3</th><th>4</th><th>5</th><th>6</th><th>7</th><th></th></tr>
</thead>
<tbody>
<tr class="k2-const"><td><code>DWELL</code></td><td>3</td><td>3</td><td>3</td><td>3</td><td>3</td><td>3</td><td>3</td><td>3</td><td>…</td></tr>
<tr class="k2-const"><td><code>0</code></td><td>0</td><td>0</td><td>0</td><td>0</td><td>0</td><td>0</td><td>0</td><td>0</td><td>…</td></tr>
<tr class="k2-out"><td><code>heat</code></td><td>F</td><td>T</td><td>T</td><td>T</td><td>T</td><td>T</td><td>T</td><td>T</td><td>…</td></tr>
<tr class="k2-loc"><td><code>heat &lt;&gt; pre heat</code></td><td>?</td><td>T</td><td>F</td><td>F</td><td>F</td><td>F</td><td>F</td><td>F</td><td>…</td></tr>
<tr class="k2-loc"><td><code>pre hold</code></td><td>?</td><td>0</td><td>3</td><td>2</td><td>1</td><td>0</td><td>0</td><td>0</td><td>…</td></tr>
<tr class="k2-loc"><td><code>0 -&gt; pre hold</code></td><td>0</td><td>0</td><td>3</td><td>2</td><td>1</td><td>0</td><td>0</td><td>0</td><td>…</td></tr>
<tr class="k2-loc"><td><code>hold</code></td><td>0</td><td>3</td><td>2</td><td>1</td><td>0</td><td>0</td><td>0</td><td>0</td><td>…</td></tr>
</tbody>
</table>
</div>

As with `pre heat` above,
`heat <> pre heat` is underspecified at step 0; the outer `0 ->` supplies the initialization.

```lustre
-- Declare global constants LO, HI, and DWELL
const LO: real = 18.0;
const HI: real = 22.0;
const DWELL: int = 3;

-- Model:

-- A thermometer component that reads as input the room temperature and
-- produces a binary output denoting whether or not to request heat from
-- a heater.
node Thermostat(temp: real) returns (heat: bool);
  var want: bool;
      hold: int;
      since: int;
let 
  -- Heat should be requested if the input temperature is below a
  -- predefined threshold LO.
  -- Analogously, no heat should be requested if the input temperature is
  -- above another predefined threshold HI, with HI > LO.
  -- Between those thresholds, we should maintain the previous value of
  -- the binary output.
  want = if temp < LO then true
         else if temp > HI then false
         else (false -> pre heat);

  -- Count down the steps remaining before the heater may switch again.
  hold = 0 -> (if heat <> pre heat then DWELL
               else if pre hold > 0 then pre hold - 1 else 0);

  -- Track the number of timesteps spent in the current state.
  since = any@<int>;

  -- Initially, no heat is requested. Afterwards, maintain the current
  -- request while a countdown is in progress, and otherwise follow want.
  heat = any@<bool>;

  -- Expected properties:
  -- The requested heat never switches twice within DWELL steps.
  -- The requested heat can switch for some temperature sequence.
tel
```

### Recording the time since a switch

Next, we define `since`, which tracks the number of timesteps since the last 
switch of the `heat` variable.
We reset `since` to `1` at every switch and increase it by one at every other
step, taking `1` as the initial value:

```lustre
-- Track the number of timesteps spent in the current state.
since = 1 -> (if heat <> pre heat then 1 else pre since + 1);
```

With this definition in hand, the full model is now as follows:

```lustre
-- Declare global constants LO, HI, and DWELL
const LO: real = 18.0;
const HI: real = 22.0;
const DWELL: int = 3;

-- Model:

-- A thermometer component that reads as input the room temperature and
-- produces a binary output denoting whether or not to request heat from
-- a heater.
node Thermostat(temp: real) returns (heat: bool);
  var want: bool;
      hold: int;
      since: int;
let 
  -- Heat should be requested if the input temperature is below a
  -- predefined threshold LO.
  -- Analogously, no heat should be requested if the input temperature is
  -- above another predefined threshold HI, with HI > LO.
  -- Between those thresholds, we should maintain the previous value of
  -- the binary output.
  want = if temp < LO then true
         else if temp > HI then false
         else (false -> pre heat);

  -- Count down the steps remaining before the heater may switch again.
  hold = 0 -> (if heat <> pre heat then DWELL
               else if pre hold > 0 then pre hold - 1 else 0);

  -- Track the number of timesteps spent in the current state.
  since = 1 -> (if heat <> pre heat then 1 else pre since + 1);

  -- Initially, no heat is requested. Afterwards, maintain the current
  -- request while a countdown is in progress, and otherwise follow want.
  heat = any@<bool>;

  -- Expected properties:
  -- The requested heat never switches twice within DWELL steps.
  -- The requested heat can switch for some temperature sequence.
tel
```

### Defining the output

Finally, we define the output variable `heat`.
The heater starts off, and at every later step keeps its current state if a
countdown is in progress and otherwise adopts what the room is requesting:

```lustre
heat = false -> (if pre hold > 0 then pre heat else want);
```

We test `pre hold` rather than `hold`, or else the definition would be **circular** 
and rejected by Kind 2. 
A definition is circular when there is a cycle in the dependency graph
of the definitions of the current values of variables 
(e.g., `x = y; y = x;` is circular). 
Circularity can be broken by referring to the previous value of a variable 
instead of the current value (e.g., `x = y; y = pre x` is not circular).

The model is now complete:

```lustre
-- Declare global constants LO, HI, and DWELL
const LO: real = 18.0;
const HI: real = 22.0;
const DWELL: int = 3;

-- Model:

-- A thermometer component that reads as input the room temperature and
-- produces a binary output denoting whether or not to request heat from
-- a heater.
node Thermostat(temp: real) returns (heat: bool);
  var want: bool;
      hold: int;
      since: int;
let 
  -- Heat should be requested if the input temperature is below a
  -- predefined threshold LO.
  -- Analogously, no heat should be requested if the input temperature is
  -- above another predefined threshold HI, with HI > LO.
  -- Between those thresholds, we should maintain the previous value of
  -- the binary output.
  want = if temp < LO then true
         else if temp > HI then false
         else (false -> pre heat);

  -- Count down the steps remaining before the heater may switch again.
  hold = 0 -> (if heat <> pre heat then DWELL
               else if pre hold > 0 then pre hold - 1 else 0);

  -- Track the number of timesteps spent in the current state.
  since = 1 -> (if heat <> pre heat then 1 else pre since + 1);

  -- Initially, no heat is requested. Afterwards, maintain the current
  -- request while a countdown is in progress, and otherwise follow want.
  heat = false -> (if pre hold > 0 then pre heat else want);

  -- Expected properties:
  -- The requested heat never switches twice within DWELL steps.
  -- The requested heat can switch for some temperature sequence.
tel
```

## Writing the expected properties

The two remaining sketch comments are the expected properties.

We expect the first property to hold at every timestep in every system execution, i.e., 
be **invariant**.
We encode properties to check for invariance with `check` statements.

```lustre
-- The requested heat never switches twice within DWELL steps.
check "min dwell" true -> ((heat <> pre heat) => pre since >= DWELL);
```

The `=>` operator is Boolean implication. The outer `true ->` makes the property
trivially true at step 0, where `pre heat` and `pre since` are underspecified. 
Intuitively, the property is vacuously true initially, 
as the `heat` value cannot switch values within a single timestep.

{{< callout type="info" >}}
Do not confuse `=>`, Boolean implication, with `->`, the initialization
operator. 
{{< /callout >}}

The second property asks whether *some* execution reaches a step at which the
expression holds. Such a property is a **reachability** property, written with
`check reachable`:

```lustre
-- The requested heat can switch for some temperature sequence.
check reachable "can switch" false -> (heat <> pre heat);
```

{{< callout >}}
**Invariance vs. reachability**

Use `check` for a property that must hold at every step of every execution.
Use `check reachable` when a single execution suffices to show that a
behavior is possible. Here we need both checks, as a thermostat that always
outputs `false` would satisfy the dwell time property without ever
switching the heater on.
{{< /callout >}}

```lustre
-- Declare global constants LO, HI, and DWELL
const LO: real = 18.0;
const HI: real = 22.0;
const DWELL: int = 3;

-- Model:

-- A thermometer component that reads as input the room temperature and
-- produces a binary output denoting whether or not to request heat from
-- a heater.
node Thermostat(temp: real) returns (heat: bool);
  var want: bool;
      hold: int;
      since: int;
let 
  -- Heat should be requested if the input temperature is below a
  -- predefined threshold LO.
  -- Analogously, no heat should be requested if the input temperature is
  -- above another predefined threshold HI, with HI > LO.
  -- Between those thresholds, we should maintain the previous value of
  -- the binary output.
  want = if temp < LO then true
         else if temp > HI then false
         else (false -> pre heat);

  -- Count down the steps remaining before the heater may switch again.
  hold = 0 -> (if heat <> pre heat then DWELL
               else if pre hold > 0 then pre hold - 1 else 0);

  -- Track the number of timesteps spent in the current state.
  since = 1 -> (if heat <> pre heat then 1 else pre since + 1);

  -- Initially, no heat is requested. Afterwards, maintain the current
  -- request while a countdown is in progress, and otherwise follow want.
  heat = false -> (if pre hold > 0 then pre heat else want);

  -- Expected properties:

  -- The requested heat never switches twice within DWELL steps.
  check "min dwell" true -> ((heat <> pre heat) => pre since >= DWELL);

  -- The requested heat can switch for some temperature sequence.
  check reachable "can switch" false -> (heat <> pre heat);
tel
```

## Reading the counterexample

Kind 2 reports that 
the reachability property holds, but `min dwell` does not. 
As evidence, Kind 2 printed a
**counterexample**: an execution of the model that violates the property.

```text
<Success> Property can switch is reachable by property directed reachability (QE) for k=1 after 0.017s.

<Failure> Property min dwell is invalid by property directed reachability (QE) for k=1 after 0.017s.

Counterexample:
  Node Thermostat ()
    == Mode(s) ==

    == Inputs ==
    temp   0  0
    == Outputs ==
    heat  ff tt
    == Locals ==
    want  tt tt
    hold   0  3
    since  1  1


--------------------------------------------------------------------------------
Summary of Properties:
--------------------------------------------------------------------------------
can switch: reachable after 1 steps
  (false -> (heat <> (pre heat)))

min dwell: invalid after 1 steps
  (true -> ((heat <> (pre heat)) => ((pre since) >= DWELL)))

================================================================================
```

At step 0 the temperature is `0`, below `LO`, so `want` is true. The heater is
nevertheless off, because `heat` takes its initial value `false`, and no
countdown is in progress, so `hold` is `0`. At step 1, `pre hold` is `0`, so the
heater is free to follow `want` and `heat` becomes true. That is a heat switch, and
`hold` is loaded with `DWELL`. But `pre since`, the value of `since` at step 0,
is only `1` (less than `DWELL`, which is `3` in this model), so the property fails.

The defect is in the initial value of `since`.

### Correcting the initial value of `since`

```lustre
since = 1 -> (if heat <> pre heat then 1 else pre since + 1);
```

Initializing `since` to `1` says that when the model starts, the heater has been
in its current state for exactly one timestep, as though it has just been switched.
Our English system description notes that "initially, no heat is requested", 
which we read as the heater having been off for longer than any
dwell time we might require. 
We state that by instead initializing `since` to `DWELL`:

```lustre
since = DWELL -> (if heat <> pre heat then 1 else pre since + 1);
```

Save the result as `02_thermostat_fixed.lus`:

```lustre
-- Declare global constants LO, HI, and DWELL
const LO: real = 18.0;
const HI: real = 22.0;
const DWELL: int = 3;

-- Model:

-- A thermometer component that reads as input the room temperature and
-- produces a binary output denoting whether or not to request heat from
-- a heater.
node Thermostat(temp: real) returns (heat: bool);
  var want: bool;
      hold: int;
      since: int;
let 
  -- Heat should be requested if the input temperature is below a
  -- predefined threshold LO.
  -- Analogously, no heat should be requested if the input temperature is
  -- above another predefined threshold HI, with HI > LO.
  -- Between those thresholds, we should maintain the previous value of
  -- the binary output.
  want = if temp < LO then true
         else if temp > HI then false
         else (false -> pre heat);

  -- Count down the steps remaining before the heater may switch again.
  hold = 0 -> (if heat <> pre heat then DWELL
               else if pre hold > 0 then pre hold - 1 else 0);

  -- Track the number of timesteps spent in the current state.
  since = DWELL -> (if heat <> pre heat then 1 else pre since + 1);

  -- Initially, no heat is requested. Afterwards, maintain the current
  -- request while a countdown is in progress, and otherwise follow want.
  heat = false -> (if pre hold > 0 then pre heat else want);

  -- Expected properties:

  -- The requested heat never switches twice within DWELL steps.
  check "min dwell" true -> ((heat <> pre heat) => pre since >= DWELL);

  -- The requested heat can switch for some temperature sequence.
  check reachable "can switch" false -> (heat <> pre heat);
tel
```

## Proving the property

With that correction, Kind 2 proves both properties:

```text
<Success> Property can switch is reachable by property directed reachability (QE) for k=1 after 0.081s.

<Success> Property min dwell is valid by inductive step after 0.119s.

--------------------------------------------------------------------------------
Summary of Properties:
--------------------------------------------------------------------------------
can switch: reachable after 1 steps
  (false -> (heat <> (pre heat)))

min dwell: valid (k=14)
  (true -> ((heat <> (pre heat)) => ((pre since) >= 3)))

================================================================================
```

## Checking that the heater can switch

The dwell property is an implication, and an implication is satisfied whenever
its left-hand side is false. It is therefore also true of a thermostat that
never switches at all: if the model's inputs were constrained by mistake so that
switching became impossible, `min dwell` would still be proved and the proof
would mean nothing. Such a property is **vacuously true**.

Our `can switch` property already guards against this. 
However, such a pattern is common in cases where a property is of the 
form `A => B`; here, we want to be sure that it is possible for `A` to be true. 
Kind 2 provides dedicated syntax for properties of this form:

```lustre
check A provided B;
```

This query checks both that `B => A` is invariant *and* that `B` is reachable. 
The second half is reported as a separate property named `Guard of ...`, 
and an unreachable guard fails the run even though the implication was proved.

Our dwell property already *almost* has this shape. 
We can rewrite it to have the form `B => A` by pushing the initialization 
inside the operands of the implication. 
Then, we can use `provided` rather than implication:

```lustre
-- The requested heat never switches twice within DWELL steps.
check "min dwell" (true -> (pre since >= DWELL))
        provided (false -> (heat <> pre heat));
```

Using the above instead of the two original properties, 
Kind 2 produces the following output:

```text
<Success> Property Guard of min dwell is reachable by bounded model checking for k=1 after 0.015s.

<Success> Property min dwell is valid by inductive step after 0.065s.

--------------------------------------------------------------------------------
Summary of Properties:
--------------------------------------------------------------------------------
Guard of min dwell: reachable after 1 steps
  (false -> (heat <> (pre heat)))

min dwell: valid (k=17)
  ((false -> (heat <> (pre heat))) => (true -> ((pre since) >= 3)))

================================================================================
```

### An over-constrained model

To see the `provided` clause catch a modeling error, suppose we record an assumption about the
temperature sensor directly on the input declaration:

```lustre
node Thermostat(temp: real | temp >= LO and temp <= HI) returns (heat: bool);
```

The notation `temp: real | <predicate>` is a **refinement type**: a base type
narrowed by a predicate. On an input variable, Kind 2 treats it as an assumption:
only executions with an input temperature between `LO` and `HI` (inclusive) are considered.
Between the thresholds `want` keeps the previous heater state, so the heater
never switches and the dwell property becomes vacuous. See
[Refinement Types]({{< relref "/lucent-primer#refinement-types" >}}).

```text
<Success> Property min dwell is valid by inductive step after 0.016s.

<Failure> Property Guard of min dwell is unreachable by inductive step after 0.016s.

--------------------------------------------------------------------------------
Summary of Properties:
--------------------------------------------------------------------------------
Guard of min dwell: unreachable (k=1)
  (false -> (heat <> (pre heat)))

min dwell: valid (k=1)
  ((false -> (heat <> (pre heat))) => (true -> ((pre since) >= 3)))

================================================================================
```

The dwell property is **valid**, but the guard is **unreachable**, so there is no execution 
that exercises the consequent (second operand) of the `min dwell` implication.

Standalone `check reachable` properties may be bounded: `within n` requires a
witness within `n` steps, `from n` one no earlier than step `n`, and `at n` one
at exactly step `n`. Two such checks ask whether the heater can run at all, and
within five steps:

```lustre
check reachable "the heater can run" heat;
check reachable "and within five steps" heat within 5;
```

Running Kind 2 on this version reports:

```text
Summary of Properties:
--------------------------------------------------------------------------------
and within five steps: unreachable in 5 steps or less (k=1)
  heat

the heater can run: unreachable (k=1)
  heat

Guard of min dwell: unreachable (k=1)
  (false -> (heat <> (pre heat)))

min dwell: valid (k=1)
  ((false -> (heat <> (pre heat))) => (true -> ((pre since) >= 3)))

================================================================================
```

Both are unreachable: under this assumption the heater cannot come on at all.
See
[Reachability Properties]({{< relref "/lucent-primer#reachability-properties" >}})
and
[Conditional Properties]({{< relref "/lucent-primer#conditional-properties" >}}).

In the [next example]({{< relref "/tutorial/message-queue" >}}), we will
model a queue using lists and check that messages come out in the order
they arrived.
