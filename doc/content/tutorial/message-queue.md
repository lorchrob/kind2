---
title: "A List-Based Queue"
weight: 2
---

We will model a FIFO queue using a single list, with the oldest message
at the head. Dequeuing takes constant time, but enqueueing a message
requires traversing the entire list. Later we will switch to a two-list
implementation and use Kind 2 to check it against the original model.

## Sketching the queue

We assume an unbounded queue and allow at most one operation per step.
If we allowed simultaneous enqueues and dequeues, we would have to decide
whether a message added to an empty queue could be removed in the same step.

```lustre
-- Model:
-- The queue starts empty and has no fixed capacity.
-- At each step, the queue receives an action and a message x.
-- DoEnqueue adds x to the back of the queue.
-- DoDequeue removes and returns the oldest message, if there is one.
-- Idle leaves the queue unchanged.
-- Only a successful dequeue returns a message.

-- Expected properties:
-- Dequeueing from an empty queue leaves it empty and returns no message.
-- Starting with an empty queue, enqueueing x and then dequeueing
-- returns x and leaves the queue empty.
-- On a nonempty queue, enqueueing x and dequeueing in either order
-- gives the same remaining queue and the same dequeued message.
-- Each enqueue increases the length of the queue by one.
-- The two implementations agree on the contents and reply at every step.
```

## Representing messages and queues

For now, suppose our messages are integers. What should we return if we
try to read the front of an empty queue? We could return 0, but then
we would have no way to tell whether the queue was empty or its oldest
message was 0.

We can distinguish these cases with an **algebraic datatype**. We call
the type `Option` and give it two *constructors*, `None` and `Some`.
The value `None` denotes the absence of a message, whereas `Some(0)`
denotes a message whose value is 0.

The datatype `List` also has two constructors. We use `Nil` for the
empty list and `Cons(h, t)` for a list whose first element is `h`
and whose remaining elements form the list `t`. Since the tail is
itself a list, the definition of `List` is *recursive*.

```lustre
-- Model:
-- The queue starts empty and has no fixed capacity.
-- At each step, the queue receives an action and a message x.
-- DoEnqueue adds x to the back of the queue.
-- DoDequeue removes and returns the oldest message, if there is one.
-- Idle leaves the queue unchanged.
-- A successful dequeue returns Some(m), where m is the removed message.
-- All other actions, including a dequeue on an empty queue, return None.

-- Expected properties:
-- Dequeueing from an empty queue leaves it empty and returns no message.
-- Starting with an empty queue, enqueueing x and then dequeueing
-- returns x and leaves the queue empty.
-- On a nonempty queue, enqueueing x and dequeueing in either order
-- gives the same remaining queue and the same dequeued message.
-- Each enqueue increases the length of the queue by one.
-- The two implementations agree on the contents and reply at every step.
-- Front never tries to read the head of an empty list.

datatype List = Nil | Cons(head: int, tail: List);
datatype Action = Idle | DoEnqueue | DoDequeue;
datatype Option = None | Some(value: int);
```

For example, the queue containing 4 followed by 9 is
`Cons(4, Cons(9, Nil))`. Its head is 4 and its tail is `Cons(9, Nil)`.

The datatype `Action` tells us what to do at each step.
Its constructors take no arguments. We will supply the message to
enqueue separately, as an input to the queue. We use the names
`DoEnqueue` and `DoDequeue` here so we can use `Enqueue` and `Dequeue`
for the functions that perform those operations.

See [Algebraic Datatypes]({{< relref "/inputs-and-outputs/algebraic-datatypes" >}})
for more on declaring and using constructors.

## Reading the front of the queue

Given a list `xs`, we would like `Front(xs)` to return `Some(xs.head)`
if the list is nonempty and `None` otherwise. We only need the current
value of `xs` to compute the result, so we can define `Front` as a
Lucent **function**.

The expression `Cons?(xs)` tests whether `xs` was built with `Cons`.
If so, we can use the *selector* `xs.head` to read its first element.
Our first attempt at defining `Front` uses both expressions.

```lustre
-- Model:
-- The queue starts empty and has no fixed capacity.
-- At each step, the queue receives an action and a message x.
-- DoEnqueue adds x to the back of the queue.
-- DoDequeue removes and returns the oldest message, if there is one.
-- Idle leaves the queue unchanged.
-- A successful dequeue returns Some(m), where m is the removed message.
-- All other actions, including a dequeue on an empty queue, return None.

-- Expected properties:
-- Dequeueing from an empty queue leaves it empty and returns no message.
-- Starting with an empty queue, enqueueing x and then dequeueing
-- returns x and leaves the queue empty.
-- On a nonempty queue, enqueueing x and dequeueing in either order
-- gives the same remaining queue and the same dequeued message.
-- Each enqueue increases the length of the queue by one.
-- The two implementations agree on the contents and reply at every step.
-- Front never tries to read the head of an empty list.

datatype List = Nil | Cons(head: int, tail: List);
datatype Action = Idle | DoEnqueue | DoDequeue;
datatype Option = None | Some(value: int);

function Front(xs: List) returns (item: Option);
let
  item = if Cons?(xs) then Some(xs.head) else None;
tel
```

Save the file as `06_list_front_eager.lus` and run Kind 2.

```bash
kind2 06_list_front_eager.lus
```

Although we haven't written a single `check` statement, Kind 2 reports
that a property named `Selector` is invalid. The counterexample has
`xs = Nil`.

Whenever we use `xs.head`, Kind 2 checks that `xs` has a `head` field.
Only `Cons` has one. We seem to have accounted for this by testing
`Cons?(xs)`, but Lucent's `if` is *eager*. It evaluates both branches,
even when it only needs the value of the `else` branch. In particular,
it evaluates `xs.head` when `xs` is `Nil`.

### Guarding the selector

The *lazy* conditional, `when`, evaluates only the selected branch.
Let's replace `if` with `when` and run the same check.

```lustre
-- Model:
-- The queue starts empty and has no fixed capacity.
-- At each step, the queue receives an action and a message x.
-- DoEnqueue adds x to the back of the queue.
-- DoDequeue removes and returns the oldest message, if there is one.
-- Idle leaves the queue unchanged.
-- A successful dequeue returns Some(m), where m is the removed message.
-- All other actions, including a dequeue on an empty queue, return None.

-- Expected properties:
-- Dequeueing from an empty queue leaves it empty and returns no message.
-- Starting with an empty queue, enqueueing x and then dequeueing
-- returns x and leaves the queue empty.
-- On a nonempty queue, enqueueing x and dequeueing in either order
-- gives the same remaining queue and the same dequeued message.
-- Each enqueue increases the length of the queue by one.
-- The two implementations agree on the contents and reply at every step.
-- Front never tries to read the head of an empty list.

datatype List = Nil | Cons(head: int, tail: List);
datatype Action = Idle | DoEnqueue | DoDequeue;
datatype Option = None | Some(value: int);

function Front(xs: List) returns (item: Option);
let
  item = when Cons?(xs) then Some(xs.head) else None;
tel
```

Save this version as `07_list_front_guarded.lus`.

```bash
kind2 07_list_front_guarded.lus
```

Kind 2 now proves the property. The only time we evaluate `xs.head`
is when `Cons?(xs)` holds.

{{< callout >}}
**Eager vs. lazy conditionals**

Use `when` if a branch should run only when selected, as with the
access to `xs.head` above. Use `if` when both branches should run at
every step. For instance, a node in one branch of an `if` keeps
updating its state even on steps when we ignore its output.
{{< /callout >}}

See [Lazy Operators]({{< relref "/lucent-primer#lazy-operators" >}})
for the lazy counterparts of other Lucent operators.

### Removing the first message

To dequeue a message, we need both the message at the front and the
queue that remains after removing it. In our example, dequeueing from
`Cons(4, Cons(9, Nil))` should leave us with `Cons(9, Nil)` and return
`Some(4)`.

We could test `Cons?(q)` again and select `q.head` and `q.tail`.
Instead, we can **pattern match** on `q`. In the `Cons(h, t)` case,
`h` names the head and `t` names the tail. In the `Nil` case, we leave
the queue empty and return `None`.

We can now replace `Front` with `Dequeue`, which returns the remaining
queue and the reply together as a *tuple*.

```lustre
-- Model:
-- The queue starts empty and has no fixed capacity.
-- At each step, the queue receives an action and a message x.
-- DoEnqueue adds x to the back of the queue.
-- DoDequeue removes and returns the oldest message, if there is one.
-- Idle leaves the queue unchanged.
-- A successful dequeue returns Some(m), where m is the removed message.
-- All other actions, including a dequeue on an empty queue, return None.

-- Expected properties:
-- Dequeueing from an empty queue leaves it empty and returns no message.
-- Starting with an empty queue, enqueueing x and then dequeueing
-- returns x and leaves the queue empty.
-- On a nonempty queue, enqueueing x and dequeueing in either order
-- gives the same remaining queue and the same dequeued message.
-- Each enqueue increases the length of the queue by one.
-- The two implementations agree on the contents and reply at every step.

datatype List = Nil | Cons(head: int, tail: List);
datatype Action = Idle | DoEnqueue | DoDequeue;
datatype Option = None | Some(value: int);

function Dequeue(q: List) returns (r: [List, Option]);
let
  r = match q with
  | Nil:        '(Nil, None)
  | Cons(h, t): '(t, Some(h))
  end;
tel
```

The return type `[List, Option]` tells us the type of each component
of the tuple. Notice the apostrophe in `'(t, Some(h))`. It tells Lucent
to construct a tuple. If we call the result `r`, then `r[0]` is the
remaining queue and `r[1]` is the reply.
See [Tuples]({{< relref "/inputs-and-outputs/tuples" >}}).

### Adding a message

We already know how to add an element to a list using `Cons`. Let's
try defining `Enqueue(q, x)` as `Cons(x, q)`. Before reading on, consider
what the queue will look like after we enqueue 4 and then 9.

```lustre
-- Model:
-- The queue starts empty and has no fixed capacity.
-- At each step, the queue receives an action and a message x.
-- DoEnqueue adds x to the back of the queue.
-- DoDequeue removes and returns the oldest message, if there is one.
-- Idle leaves the queue unchanged.
-- A successful dequeue returns Some(m), where m is the removed message.
-- All other actions, including a dequeue on an empty queue, return None.

-- Expected properties:
-- Dequeueing from an empty queue leaves it empty and returns no message.
-- Starting with an empty queue, enqueueing x and then dequeueing
-- returns x and leaves the queue empty.
-- On a nonempty queue, enqueueing x and dequeueing in either order
-- gives the same remaining queue and the same dequeued message.
-- Each enqueue increases the length of the queue by one.
-- The two implementations agree on the contents and reply at every step.

datatype List = Nil | Cons(head: int, tail: List);
datatype Action = Idle | DoEnqueue | DoDequeue;
datatype Option = None | Some(value: int);

function Enqueue(q: List; x: int) returns (r: List);
let
  r = Cons(x, q);
tel

function Dequeue(q: List) returns (r: [List, Option]);
let
  r = match q with
  | Nil:        '(Nil, None)
  | Cons(h, t): '(t, Some(h))
  end;
tel
```

## Defining the queue node

Both `Enqueue` and `Dequeue` take a list as input. A user of the queue
should only have to supply an action and, when enqueueing, a message.
The queue itself should remember which messages it holds.

We use a **node** for this purpose. At each step the input `action`
specifies the operation, and `x` supplies the message. We ignore `x`
unless `action` is `DoEnqueue`. As in the thermostat example, we use
`any` for the output `item` until we are ready to define it.

```lustre
-- Model:
-- The queue starts empty and has no fixed capacity.
-- At each step, the queue receives an action and a message x.
-- DoEnqueue adds x to the back of the queue.
-- DoDequeue removes and returns the oldest message, if there is one.
-- Idle leaves the queue unchanged.
-- A successful dequeue returns Some(m), where m is the removed message.
-- All other actions, including a dequeue on an empty queue, return None.

-- Expected properties:
-- Dequeueing from an empty queue leaves it empty and returns no message.
-- Starting with an empty queue, enqueueing x and then dequeueing
-- returns x and leaves the queue empty.
-- On a nonempty queue, enqueueing x and dequeueing in either order
-- gives the same remaining queue and the same dequeued message.
-- Each enqueue increases the length of the queue by one.
-- The two implementations agree on the contents and reply at every step.

datatype List = Nil | Cons(head: int, tail: List);
datatype Action = Idle | DoEnqueue | DoDequeue;
datatype Option = None | Some(value: int);

function Enqueue(q: List; x: int) returns (r: List);
let
  r = Cons(x, q);
tel

function Dequeue(q: List) returns (r: [List, Option]);
let
  r = match q with
  | Nil:        '(Nil, None)
  | Cons(h, t): '(t, Some(h))
  end;
tel

node Queue(action: Action; x: int) returns (item: Option);
let
  item = any@<Option>;
tel
```

### Declaring the local variables

We use `before` for the list of messages at the start of the step and
`contents` for the list after we perform the operation.

Like `Dequeue`, each operation will produce a pair consisting of the
updated queue and a reply. We call this pair `step`. Even before we
define how to compute it, we can write the equations for `contents`
and `item` in terms of its two components.

```lustre
-- Model:
-- The queue starts empty and has no fixed capacity.
-- At each step, the queue receives an action and a message x.
-- DoEnqueue adds x to the back of the queue.
-- DoDequeue removes and returns the oldest message, if there is one.
-- Idle leaves the queue unchanged.
-- A successful dequeue returns Some(m), where m is the removed message.
-- All other actions, including a dequeue on an empty queue, return None.

-- Expected properties:
-- Dequeueing from an empty queue leaves it empty and returns no message.
-- Starting with an empty queue, enqueueing x and then dequeueing
-- returns x and leaves the queue empty.
-- On a nonempty queue, enqueueing x and dequeueing in either order
-- gives the same remaining queue and the same dequeued message.
-- Each enqueue increases the length of the queue by one.
-- The two implementations agree on the contents and reply at every step.

datatype List = Nil | Cons(head: int, tail: List);
datatype Action = Idle | DoEnqueue | DoDequeue;
datatype Option = None | Some(value: int);

function Enqueue(q: List; x: int) returns (r: List);
let
  r = Cons(x, q);
tel

function Dequeue(q: List) returns (r: [List, Option]);
let
  r = match q with
  | Nil:        '(Nil, None)
  | Cons(h, t): '(t, Some(h))
  end;
tel

node Queue(action: Action; x: int) returns (item: Option);
var
  before, contents: List;
  step: [List, Option];
let
  before = any@<List>;
  step = any@<[List, Option]>;
  contents = step[0];
  item = step[1];
tel
```

### Remembering the previous contents

At step 0, `before` is the empty list. At every subsequent step, we
start with the queue left by the previous operation. We can express
both cases with the same two operators we used in the thermostat,
`->` and `pre`.

```lustre
-- Model:
-- The queue starts empty and has no fixed capacity.
-- At each step, the queue receives an action and a message x.
-- DoEnqueue adds x to the back of the queue.
-- DoDequeue removes and returns the oldest message, if there is one.
-- Idle leaves the queue unchanged.
-- A successful dequeue returns Some(m), where m is the removed message.
-- All other actions, including a dequeue on an empty queue, return None.

-- Expected properties:
-- Dequeueing from an empty queue leaves it empty and returns no message.
-- Starting with an empty queue, enqueueing x and then dequeueing
-- returns x and leaves the queue empty.
-- On a nonempty queue, enqueueing x and dequeueing in either order
-- gives the same remaining queue and the same dequeued message.
-- Each enqueue increases the length of the queue by one.
-- The two implementations agree on the contents and reply at every step.

datatype List = Nil | Cons(head: int, tail: List);
datatype Action = Idle | DoEnqueue | DoDequeue;
datatype Option = None | Some(value: int);

function Enqueue(q: List; x: int) returns (r: List);
let
  r = Cons(x, q);
tel

function Dequeue(q: List) returns (r: [List, Option]);
let
  r = match q with
  | Nil:        '(Nil, None)
  | Cons(h, t): '(t, Some(h))
  end;
tel

node Queue(action: Action; x: int) returns (item: Option);
var
  before, contents: List;
  step: [List, Option];
let
  before = Nil -> pre contents;
  step = any@<[List, Option]>;
  contents = step[0];
  item = step[1];
tel
```

### Defining the transition

All that remains is to define `step`. We write a function `Step` that
matches on the action. In the `Idle` case, we keep the queue as is.
In the `DoEnqueue` case, we add `x`. Neither operation removes a message,
so both return `None` as the reply. In the `DoDequeue` case, `Dequeue(q)`
already gives us the pair we need.

```lustre
-- Model:
-- The queue starts empty and has no fixed capacity.
-- At each step, the queue receives an action and a message x.
-- DoEnqueue adds x to the back of the queue.
-- DoDequeue removes and returns the oldest message, if there is one.
-- Idle leaves the queue unchanged.
-- A successful dequeue returns Some(m), where m is the removed message.
-- All other actions, including a dequeue on an empty queue, return None.

-- Expected properties:
-- Dequeueing from an empty queue leaves it empty and returns no message.
-- Starting with an empty queue, enqueueing x and then dequeueing
-- returns x and leaves the queue empty.
-- On a nonempty queue, enqueueing x and dequeueing in either order
-- gives the same remaining queue and the same dequeued message.
-- Each enqueue increases the length of the queue by one.
-- The two implementations agree on the contents and reply at every step.

datatype List = Nil | Cons(head: int, tail: List);
datatype Action = Idle | DoEnqueue | DoDequeue;
datatype Option = None | Some(value: int);

function Enqueue(q: List; x: int) returns (r: List);
let
  r = Cons(x, q);
tel

function Dequeue(q: List) returns (r: [List, Option]);
let
  r = match q with
  | Nil:        '(Nil, None)
  | Cons(h, t): '(t, Some(h))
  end;
tel

function Step(q: List; action: Action; x: int) returns (r: [List, Option]);
let
  r = match action with
  | Idle:      '(q, None)
  | DoEnqueue: '(Enqueue(q, x), None)
  | DoDequeue: Dequeue(q)
  end;
tel

node Queue(action: Action; x: int) returns (item: Option);
var
  before, contents: List;
  step: [List, Option];
let
  before = Nil -> pre contents;
  step = Step(before, action, x);
  contents = step[0];
  item = step[1];
tel
```

{{< callout >}}
**Functions vs. nodes**

Use a function when the current inputs suffice to compute the result.
Even though `Step` computes the next state, it gets the entire queue
as an argument. Use a node when the computation needs memory. Here
`Queue` remembers the result of the previous operation with `pre contents`.
{{< /callout >}}

We can now reason about a single call to `Step` on an arbitrary queue
without first constructing a sequence of inputs to fill it.

## Checking the first implementation

We can state the first three properties of our sketch as equations
involving `Enqueue` and `Dequeue`. Since both are functions, we can
try out several sequences of operations on the same queue without
changing its state.

The first two equations tell us what happens when we start with an
empty queue. We should have `Dequeue(Nil) = '(Nil, None)` and, for
any message `x`, `Dequeue(Enqueue(Nil, x)) = '(Nil, Some(x))`.
Would a stack satisfy these equations too?

For the third property, suppose that `Dequeue(q)` returns `'(r, Some(y))`.
If we enqueue `x` before we dequeue, we should still get `y` back, and
the remaining queue should be `Enqueue(r, x)`. In other words, on a
nonempty queue the two operations *commute*.

In the check below, `before` plays the role of `q`. We use
`Dequeue(before)[0]` for `r` and `Dequeue(before)[1]` for `Some(y)`.
The guard `Cons?(before)` matters. On an empty queue, the order of
the operations determines whether we get a message back at all.

```lustre
-- Model:
-- The queue starts empty and has no fixed capacity.
-- At each step, the queue receives an action and a message x.
-- DoEnqueue adds x to the back of the queue.
-- DoDequeue removes and returns the oldest message, if there is one.
-- Idle leaves the queue unchanged.
-- A successful dequeue returns Some(m), where m is the removed message.
-- All other actions, including a dequeue on an empty queue, return None.

-- Expected properties:
-- Dequeueing from an empty queue leaves it empty and returns no message.
-- Starting with an empty queue, enqueueing x and then dequeueing
-- returns x and leaves the queue empty.
-- On a nonempty queue, enqueueing x and dequeueing in either order
-- gives the same remaining queue and the same dequeued message.
-- Each enqueue increases the length of the queue by one.
-- The two implementations agree on the contents and reply at every step.

datatype List = Nil | Cons(head: int, tail: List);
datatype Action = Idle | DoEnqueue | DoDequeue;
datatype Option = None | Some(value: int);

function Enqueue(q: List; x: int) returns (r: List);
let
  r = Cons(x, q);
tel

function Dequeue(q: List) returns (r: [List, Option]);
let
  r = match q with
  | Nil:        '(Nil, None)
  | Cons(h, t): '(t, Some(h))
  end;
tel

function Step(q: List; action: Action; x: int) returns (r: [List, Option]);
let
  r = match action with
  | Idle:      '(q, None)
  | DoEnqueue: '(Enqueue(q, x), None)
  | DoDequeue: Dequeue(q)
  end;
tel

node Queue(action: Action; x: int) returns (item: Option);
var
  before, contents: List;
  step: [List, Option];
let
  before = Nil -> pre contents;
  step = Step(before, action, x);
  contents = step[0];
  item = step[1];
  check "empty"
    Dequeue(Nil) = '(Nil, None);
  check "round trip"
    Dequeue(Enqueue(Nil, x)) = '(Nil, Some(x));
  check "commute" Cons?(before) =>
    Dequeue(Enqueue(before, x)) =
      '(Enqueue(Dequeue(before)[0], x), Dequeue(before)[1]);
tel
```

Save the model as `08_list_queue_lifo.lus` and check the three laws.

```bash
kind2 08_list_queue_lifo.lus
```

Kind 2 proves `empty` and `round trip` but finds a counterexample to
`commute`. To see what went wrong, suppose the queue contains just 4
and the new message is 9. We write `[4]` for `Cons(4, Nil)`.

| Order of operations | Remaining queue | Dequeue reply |
| --- | --- | --- |
| Enqueue 9, then dequeue | `[4]` | `Some(9)` |
| Dequeue, then enqueue 9 | `[9]` | `Some(4)` |

Our `Enqueue` puts 9 at the head of the list, right where `Dequeue`
will find it. We have implemented a stack. The first two checks only
exercise queues of length zero or one, where a stack and a FIFO queue
behave identically.

## Adding a message at the back

We want the second enqueue to produce `Cons(4, Cons(9, Nil))`. To get
there, we need to keep the 4 at the front and add the 9 to the empty
list that follows it.

More generally, we can append a list `r` to the end of a list `q` by
considering the two ways we can construct `q`. If `q` is `Nil`, the
result is just `r`. If `q` is `Cons(h, t)`, we keep `h` at the front
and append `r` to `t`. This gives us a *recursive* definition of
`Append`. To enqueue a single message `x`, we take `r` to be the
one-element list `Cons(x, Nil)`.

In Lucent we mark a recursive function with `rec` and give it a
`decreases` clause in its contract, between `con` and `noc`. The
clause tells Kind 2 how to check that the recursion terminates.
Here we write `decreases q` because each recursive call takes the tail
`t` of `q` as its first argument. Each time we make a call, we have one
fewer element to go through.

```lustre
-- Model:
-- The queue starts empty and has no fixed capacity.
-- At each step, the queue receives an action and a message x.
-- DoEnqueue adds x to the back of the queue.
-- DoDequeue removes and returns the oldest message, if there is one.
-- Idle leaves the queue unchanged.
-- A successful dequeue returns Some(m), where m is the removed message.
-- All other actions, including a dequeue on an empty queue, return None.

-- Expected properties:
-- Dequeueing from an empty queue leaves it empty and returns no message.
-- Starting with an empty queue, enqueueing x and then dequeueing
-- returns x and leaves the queue empty.
-- On a nonempty queue, enqueueing x and dequeueing in either order
-- gives the same remaining queue and the same dequeued message.
-- Each enqueue increases the length of the queue by one.
-- The two implementations agree on the contents and reply at every step.

datatype List = Nil | Cons(head: int, tail: List);
datatype Action = Idle | DoEnqueue | DoDequeue;
datatype Option = None | Some(value: int);

function rec Append(q: List; r: List) returns (s: List);
con
  decreases q;
noc
let
  s = match q with
  | Nil:        r
  | Cons(h, t): Cons(h, Append(t, r))
  end;
tel

function Enqueue(q: List; x: int) returns (r: List);
let
  r = Append(q, Cons(x, Nil));
tel

function Dequeue(q: List) returns (r: [List, Option]);
let
  r = match q with
  | Nil:        '(Nil, None)
  | Cons(h, t): '(t, Some(h))
  end;
tel

function Step(q: List; action: Action; x: int) returns (r: [List, Option]);
let
  r = match action with
  | Idle:      '(q, None)
  | DoEnqueue: '(Enqueue(q, x), None)
  | DoDequeue: Dequeue(q)
  end;
tel

node Queue(action: Action; x: int) returns (item: Option);
var
  before, contents: List;
  step: [List, Option];
let
  before = Nil -> pre contents;
  step = Step(before, action, x);
  contents = step[0];
  item = step[1];
  check "empty"
    Dequeue(Nil) = '(Nil, None);
  check "round trip"
    Dequeue(Enqueue(Nil, x)) = '(Nil, Some(x));
  check "commute" Cons?(before) =>
    Dequeue(Enqueue(before, x)) =
      '(Enqueue(Dequeue(before)[0], x), Dequeue(before)[1]);
tel
```

Save the revised model as `09_list_queue_fifo.lus` and run Kind 2 again.

```bash
kind2 09_list_queue_fifo.lus
```

Kind 2 now proves all three laws. In our example, either order leaves
`[9]` in the queue and returns `Some(4)`.

Why compare the remaining queues as well as the replies? Suppose
`Enqueue` silently discarded new messages whenever the queue was
nonempty. Both orders would return `Some(4)`, but only the second
would leave us with `[9]`. The check would catch the lost message.

See [Recursive functions]({{< relref "/inputs-and-outputs/lustre#recursive-functions" >}})
for the other ways to specify a decreasing measure.

## Queues of other types

What would change if our messages were Booleans? We could replace
`int` by `bool` throughout the file and leave every equation alone.
In fact, we never inspect the value of a message.

Let's give `List`, `Append` and `Enqueue` a type parameter `T`.
We can then use the same **polymorphic** function `Append` on two
lists of integers, two lists of Booleans, and so on.

For the queue itself, we declare an [abstract type]({{< relref "/lucent-primer#abstract-types" >}})
with `type Message;`. We can still compare two messages for equality,
which is all we need to state our three laws.

{{< callout >}}
**Type parameters vs. abstract types**

Use a type parameter when callers should be able to choose the type at
each call. For instance, we can use `Append` on both `List<int>` and
`List<bool>` in the same model. Use an abstract type when the model
needs a single type whose representation we want to leave unspecified.
Here the message input to `Queue` and the value carried by `Some` must both
have type `Message`.
{{< /callout >}}

```lustre
-- Model:
-- The queue starts empty and has no fixed capacity.
-- At each step, the queue receives an action and a message x.
-- DoEnqueue adds x to the back of the queue.
-- DoDequeue removes and returns the oldest message, if there is one.
-- Idle leaves the queue unchanged.
-- A successful dequeue returns Some(m), where m is the removed message.
-- All other actions, including a dequeue on an empty queue, return None.

-- Expected properties:
-- Dequeueing from an empty queue leaves it empty and returns no message.
-- Starting with an empty queue, enqueueing x and then dequeueing
-- returns x and leaves the queue empty.
-- On a nonempty queue, enqueueing x and dequeueing in either order
-- gives the same remaining queue and the same dequeued message.
-- Each enqueue increases the length of the queue by one.
-- The two implementations agree on the contents and reply at every step.

type Message;

datatype List<T> = Nil | Cons(head: T, tail: List<T>);
datatype Action = Idle | DoEnqueue | DoDequeue;
datatype Option = None | Some(value: Message);

function rec Append<T>(q: List<T>; r: List<T>) returns (s: List<T>);
con
  decreases q;
noc
let
  s = match q with
  | Nil:        r
  | Cons(h, t): Cons(h, Append(t, r))
  end;
tel

function Enqueue<T>(q: List<T>; x: T) returns (r: List<T>);
let
  r = Append(q, Cons(x, Nil@<T>));
tel

function Dequeue(q: List<Message>) returns (r: [List<Message>, Option]);
let
  r = match q with
  | Nil:        '(Nil@<Message>, None)
  | Cons(h, t): '(t, Some(h))
  end;
tel

function Step(q: List<Message>; action: Action; x: Message)
returns (r: [List<Message>, Option]);
let
  r = match action with
  | Idle:      '(q, None)
  | DoEnqueue: '(Enqueue(q, x), None)
  | DoDequeue: Dequeue(q)
  end;
tel

node Queue(action: Action; x: Message) returns (item: Option);
var
  before, contents: List<Message>;
  step: [List<Message>, Option];
let
  before = Nil@<Message> -> pre contents;
  step = Step(before, action, x);
  contents = step[0];
  item = step[1];
  check "empty"
    Dequeue(Nil@<Message>) = '(Nil@<Message>, None);
  check "round trip"
    Dequeue(Enqueue(Nil@<Message>, x)) = '(Nil@<Message>, Some(x));
  check "commute" Cons?(before) =>
    Dequeue(Enqueue(before, x)) =
      '(Enqueue(Dequeue(before)[0], x), Dequeue(before)[1]);
tel
```

Save this version as `10_list_queue_polymorphic.lus`.

```bash
kind2 10_list_queue_polymorphic.lus
```

In `Append(t, r)`, Kind 2 can infer the type parameter from the types
of the arguments. The constructor `Nil` has no arguments, so we supply
the type explicitly. In `Enqueue` the empty list has type `List<T>`,
so we write `Nil@<T>`. In `Queue` we write `Nil@<Message>`. In a pattern
such as `| Nil:`, the type is already determined by the list we are
matching on.

See [Polymorphic Nodes]({{< relref "/lucent-primer#polymorphic-nodes" >}})
for more on type parameters and when we need to supply them explicitly.

### Requiring a nonempty list

Earlier we allowed `Front` to take an empty list and return `None`.
Suppose we already know that the list is nonempty. Can we write a
function `Head` that simply returns a value of type `T`?

We can express what we know about the argument in its type. In the
declaration `q: List<T> | Cons?(q)`, the expression after the vertical
bar restricts `q` to nonempty lists. We call this a
[refinement type]({{< relref "/lucent-primer#refinement-types" >}}).

Inside `Head` we can now read `q.head` directly. At each call to `Head`,
Kind 2 checks that the argument meets the restriction. In `Dequeue`,
we can use the lazy conditional we saw earlier to guard the call.

```lustre
-- Model:
-- The queue starts empty and has no fixed capacity.
-- At each step, the queue receives an action and a message x.
-- DoEnqueue adds x to the back of the queue.
-- DoDequeue removes and returns the oldest message, if there is one.
-- Idle leaves the queue unchanged.
-- A successful dequeue returns Some(m), where m is the removed message.
-- All other actions, including a dequeue on an empty queue, return None.

-- Expected properties:
-- Dequeueing from an empty queue leaves it empty and returns no message.
-- Starting with an empty queue, enqueueing x and then dequeueing
-- returns x and leaves the queue empty.
-- On a nonempty queue, enqueueing x and dequeueing in either order
-- gives the same remaining queue and the same dequeued message.
-- Each enqueue increases the length of the queue by one.
-- The two implementations agree on the contents and reply at every step.

type Message;

datatype List<T> = Nil | Cons(head: T, tail: List<T>);
datatype Action = Idle | DoEnqueue | DoDequeue;
datatype Option = None | Some(value: Message);

function rec Append<T>(q: List<T>; r: List<T>) returns (s: List<T>);
con
  decreases q;
noc
let
  s = match q with
  | Nil:        r
  | Cons(h, t): Cons(h, Append(t, r))
  end;
tel

function Head<T>(q: List<T> | Cons?(q)) returns (x: T);
let
  x = q.head;
tel

function Enqueue<T>(q: List<T>; x: T) returns (r: List<T>);
let
  r = Append(q, Cons(x, Nil@<T>));
tel

function Dequeue(q: List<Message>) returns (r: [List<Message>, Option]);
let
  r = when Cons?(q) then '(q.tail, Some(Head(q)))
      else '(Nil@<Message>, None);
tel

function Step(q: List<Message>; action: Action; x: Message)
returns (r: [List<Message>, Option]);
let
  r = match action with
  | Idle:      '(q, None)
  | DoEnqueue: '(Enqueue(q, x), None)
  | DoDequeue: Dequeue(q)
  end;
tel

node Queue(action: Action; x: Message) returns (item: Option);
var
  before, contents: List<Message>;
  step: [List<Message>, Option];
let
  before = Nil@<Message> -> pre contents;
  step = Step(before, action, x);
  contents = step[0];
  item = step[1];
  check "empty"
    Dequeue(Nil@<Message>) = '(Nil@<Message>, None);
  check "round trip"
    Dequeue(Enqueue(Nil@<Message>, x)) = '(Nil@<Message>, Some(x));
  check "commute" Cons?(before) =>
    Dequeue(Enqueue(before, x)) =
      '(Enqueue(Dequeue(before)[0], x), Dequeue(before)[1]);
tel
```

Save this version as `11_list_queue_refined.lus`.

```bash
kind2 11_list_queue_refined.lus
```

{{< callout >}}
**A refined input vs. an optional result**

Who knows whether the queue is empty? The caller of `Dequeue` may
have no way to tell, so `Dequeue` accepts any list and returns `None`
when there is nothing to remove. Inside the `then` branch, we already
know that `q` is nonempty. We can therefore meet the input requirement
of `Head` and get the message directly.
{{< /callout >}}

## Proving that enqueue adds one message

If `Enqueue(q, x)` returns `r`, we expect `Length(r) = Length(q) + 1`.
Where should we state this property?

{{< callout >}}
**A check in a node vs. a guarantee on a function**

Use a `check` in `Queue` to ask about the states the queue can reach.
For instance, our check of `commute` uses the list `before` at each
step. If we want to prove a fact about `Enqueue` for *every* input
list, we can put a `guarantee` in its contract. That way, the proof
also applies to other callers of `Enqueue`.
{{< /callout >}}

We define `Length` recursively. The empty list has length zero, and
the length of `Cons(h, t)` is one more than the length of `t`.
How do we use that definition to reason about `Enqueue`, which
calls another recursive function, `Append`?

### A lemma about append

Suppose we knew that `Length(Append(q, r)) = Length(q) + Length(r)`
for any two lists. Taking `r` to be the one-element list containing
`x` would give us exactly the guarantee we want.

We can prove this more general equation once, in a **lemma** called
`LengthAppend`. Its proof follows the recursion in `Append`. We do
induction on the first list, `q`.

- If `q` is `Nil`, the equation reduces to `Length(r) = 0 + Length(r)`.
  We write `auto;` to let Kind 2 discharge this case.
- If `q` is `Cons(h, t)`, the left side becomes
  `1 + Length(Append(t, r))`. The call `LengthAppend(t, r)` gives us
  the induction hypothesis, `Length(Append(t, r)) = Length(t) + Length(r)`.
  Adding one to both sides gives us the desired result.

As with `Append`, the clause `decreases q` justifies the recursive call
on the tail. A lemma needs no `rec` keyword. It has no return value,
so we call it on a line of its own in `Enqueue`.

```lustre
-- Model:
-- The queue starts empty and has no fixed capacity.
-- At each step, the queue receives an action and a message x.
-- DoEnqueue adds x to the back of the queue.
-- DoDequeue removes and returns the oldest message, if there is one.
-- Idle leaves the queue unchanged.
-- A successful dequeue returns Some(m), where m is the removed message.
-- All other actions, including a dequeue on an empty queue, return None.

-- Expected properties:
-- Dequeueing from an empty queue leaves it empty and returns no message.
-- Starting with an empty queue, enqueueing x and then dequeueing
-- returns x and leaves the queue empty.
-- On a nonempty queue, enqueueing x and dequeueing in either order
-- gives the same remaining queue and the same dequeued message.
-- Each enqueue increases the length of the queue by one.
-- The two implementations agree on the contents and reply at every step.
-- The length of Append(q, r) is the sum of the lengths of q and r.

type Message;

datatype List<T> = Nil | Cons(head: T, tail: List<T>);
datatype Action = Idle | DoEnqueue | DoDequeue;
datatype Option = None | Some(value: Message);

function rec Append<T>(q: List<T>; r: List<T>) returns (s: List<T>);
con
  decreases q;
noc
let
  s = match q with
  | Nil:        r
  | Cons(h, t): Cons(h, Append(t, r))
  end;
tel

function rec Length<T>(q: List<T>) returns (n: int)
con
  decreases q;
noc
let
  n = match q with
  | Nil:        0
  | Cons(h, t): 1 + Length(t)
  end;
tel

lemma LengthAppend<T>(q: List<T>; r: List<T>)
con
  guarantee "length of append"
    Length(Append(q, r)) = Length(q) + Length(r);
  decreases q;
noc
let
  match q with
  | Nil:        auto;
  | Cons(h, t): LengthAppend(t, r);
  end
tel

function Head<T>(q: List<T> | Cons?(q)) returns (x: T);
let
  x = q.head;
tel

function Enqueue<T>(q: List<T>; x: T) returns (r: List<T>);
con
  guarantee "length of enqueue" Length(r) = Length(q) + 1;
noc
let
  LengthAppend(q, Cons(x, Nil@<T>));
  r = Append(q, Cons(x, Nil@<T>));
tel

function Dequeue(q: List<Message>) returns (r: [List<Message>, Option]);
let
  r = when Cons?(q) then '(q.tail, Some(Head(q)))
      else '(Nil@<Message>, None);
tel

function Step(q: List<Message>; action: Action; x: Message)
returns (r: [List<Message>, Option]);
let
  r = match action with
  | Idle:      '(q, None)
  | DoEnqueue: '(Enqueue(q, x), None)
  | DoDequeue: Dequeue(q)
  end;
tel

node Queue(action: Action; x: Message) returns (item: Option);
var
  before, contents: List<Message>;
  step: [List<Message>, Option];
let
  before = Nil@<Message> -> pre contents;
  step = Step(before, action, x);
  contents = step[0];
  item = step[1];
  check "empty"
    Dequeue(Nil@<Message>) = '(Nil@<Message>, None);
  check "round trip"
    Dequeue(Enqueue(Nil@<Message>, x)) = '(Nil@<Message>, Some(x));
  check "commute" Cons?(before) =>
    Dequeue(Enqueue(before, x)) =
      '(Enqueue(Dequeue(before)[0], x), Dequeue(before)[1]);
tel
```

Save this version as `12_list_queue_length.lus` and run a modular analysis.

```bash
kind2 --modular true 12_list_queue_length.lus
```

Look for both `length of append` and `length of enqueue` in the results.
When checking `Enqueue`, Kind 2 assumes the guarantee of `LengthAppend`
for the two arguments we passed it. With `--modular true`, Kind 2 also
checks the proof of the lemma itself.

## Representing the queue with two lists

Our definition of `Enqueue` has one drawback. To add a single message,
`Append` walks the entire list. The very first version of `Enqueue`
could add a message with just one call to `Cons`. Can we keep that
definition and still get the messages back in the right order?

Suppose we keep newly arrived messages in a separate list, `back`.
Enqueueing 4 and then 9 gives us `Cons(9, Cons(4, Nil))`, just as it
did when we implemented a stack. Now, when we need to dequeue a message,
we reverse this list and put the result in `front`. We can remove 4
and leave 9 at the front. If another message arrives in the meantime,
we put it in `back` and leave 9 where it is.

The table shows both lists after each operation.

| Operation | `front` | `back` | Reply |
| --- | --- | --- | --- |
| Enqueue 4 | `[]` | `[4]` | `None` |
| Enqueue 9 | `[]` | `[9, 4]` | `None` |
| Dequeue | `[9]` | `[]` | `Some(4)` |
| Enqueue 6 | `[9]` | `[6]` | `None` |
| Dequeue | `[]` | `[6]` | `Some(9)` |
| Dequeue | `[]` | `[]` | `Some(6)` |

The fourth row illustrates why we wait until `front` is empty before
moving any messages. The next dequeue must return 9, even though 6 is
at the head of `back`. At the start of each dequeue, `Normalize` checks
whether `front` is empty. If it is, `Normalize` reverses `back`, puts
the result in `front` and empties `back`.

### Comparing the two representations

After the second enqueue, the two lists are `[]` and `[9, 4]`. In our
original model we would have just one list, `[4, 9]`. To compare them,
we need a way to read the two lists in arrival order. The function
`Contents(q)` does this by appending the reverse of `q.back` to `q.front`.

We can now set aside `Length` and its lemma and compare the messages
themselves. We keep the single-list queue as a specification and split
its `Step` function into `NextList`, which computes the new contents,
and `Reply`, which computes the reply. The new `Queue` node gives both
queues the same inputs at every step. The check `FIFO contents` compares
their contents *after* the operation. The check `FIFO reply` compares
the actual reply with the one we expected given the contents *before*
the operation. If we used the new contents to compute the expected reply
on the first dequeue above, we would expect 9 instead of 4.

### Reasoning about individual operations

Consider the contract of `Enqueue` below. Its guarantee says that the
contents after an enqueue are the old contents followed by the new
message. A caller can use this fact without knowing which list we added
the message to.

{{< callout >}}
**Opaque vs. transparent functions**

Mark a function `opaque` when you want to check that its contract alone
gives callers enough information. Here `Step` should be able to rely on
the guarantee of `Enqueue`. Mark a function `transparent` when callers
need its definition, as we do with `Contents` to prove that guarantee.
{{< /callout >}}

There is one subtlety in proving the guarantee. Write `f` for the front
list and `b` for the reverse of the back list. When we enqueue `x`,
we put it at the head of the back list. In arrival order, it comes
after all the messages in `b`. So the two ways of computing the new
contents give us slightly different expressions.

| Where we compute the contents | Expression |
| --- | --- |
| In the implementation | `Append(f, Append(b, [x]))` |
| In the contract | `Append(Append(f, b), [x])` |

The two expressions agree if `Append` is associative. Like the length
equation, this is a property of `Append` that we can prove by induction.

The lemma `AppendAssoc` follows the same pattern as `LengthAppend`.
If the first list is empty, both expressions reduce to the same list.
In the `Cons(h, t)` case, both results begin with `h`, and the call
to `AppendAssoc` on `t` establishes that their tails agree.
The lemma `AppendNil` uses the same argument to show that appending
the empty list leaves a list unchanged. We use it in `Normalize` when
we empty the back list.

Here is the complete model. Save it as `16_two_list_queue.lus`.

```lustre
-- Model:
-- The queue starts empty and has no fixed capacity.
-- At each step, the queue receives an action and a message x.
-- DoEnqueue adds x to the back of the queue.
-- DoDequeue removes and returns the oldest message, if there is one.
-- Idle leaves the queue unchanged.
-- A successful dequeue returns Some(m), where m is the removed message.
-- All other actions, including a dequeue on an empty queue, return None.
-- The two-list queue stores older messages in arrival order in front
-- and newer messages in reverse arrival order in back.

-- Expected properties:
-- The two implementations agree on the contents and reply at every step.
-- Append is associative and appending an empty list changes nothing.

type Message;

datatype List<T> = Nil | Cons(head: T, tail: List<T>);
datatype Action = Idle | DoEnqueue | DoDequeue;
datatype Option = None | Some(value: Message);
datatype QueueState<T> = Q(front: List<T>, back: List<T>);

transparent function Front(xs: List<Message>) returns (item: Option);
let
  item = match xs with | Nil: None | Cons(h, t): Some(h) end;
tel

transparent function Rest<T>(xs: List<T>) returns (ys: List<T>);
let
  ys = match xs with | Nil: Nil@<T> | Cons(h, t): t end;
tel

transparent function rec Append<T>(xs: List<T>; ys: List<T>)
returns (zs: List<T>);
con
  decreases xs;
noc
let
  zs = match xs with
  | Nil: ys
  | Cons(h, t): Cons(h, Append(t, ys))
  end;
tel

transparent function rec Reverse<T>(xs: List<T>) returns (ys: List<T>);
con
  decreases xs;
noc
let
  ys = match xs with
  | Nil: Nil@<T>
  | Cons(h, t): Append(Reverse(t), Cons(h, Nil@<T>))
  end;
tel

transparent function Contents<T>(q: QueueState<T>) returns (xs: List<T>);
let
  xs = Append(q.front, Reverse(q.back));
tel

transparent function NextList<T>(xs: List<T>; action: Action; x: T)
returns (ys: List<T>);
let
  ys = match action with
  | Idle: xs
  | DoEnqueue: Append(xs, Cons(x, Nil@<T>))
  | DoDequeue: Rest(xs)
  end;
tel

transparent function Reply(xs: List<Message>; action: Action)
returns (item: Option);
let
  item = match action with
  | Idle: None
  | DoEnqueue: None
  | DoDequeue: Front(xs)
  end;
tel

lemma AppendNil<T>(xs: List<T>)
con
  guarantee "right identity" Append(xs, Nil@<T>) = xs;
  decreases xs;
noc
let
  match xs with
  | Nil: auto;
  | Cons(h, t): AppendNil(t);
  end
tel

lemma AppendAssoc<T>(xs: List<T>; ys: List<T>; zs: List<T>)
con
  guarantee "associativity"
    Append(Append(xs, ys), zs) = Append(xs, Append(ys, zs));
  decreases xs;
noc
let
  match xs with
  | Nil: auto;
  | Cons(h, t): AppendAssoc(t, ys, zs);
  end
tel

opaque function Enqueue<T>(q: QueueState<T>; x: T)
returns (next: QueueState<T>);
con
  guarantee "enqueue contents"
    Contents(next) = Append(Contents(q), Cons(x, Nil@<T>));
noc
let
  AppendAssoc(q.front, Reverse(q.back), Cons(x, Nil@<T>));
  next = Q(q.front, Cons(x, q.back));
tel

opaque function Normalize<T>(q: QueueState<T>) returns (ready: QueueState<T>);
con
  guarantee "same contents" Contents(ready) = Contents(q);
  guarantee "front ready" Cons?(ready.front) or Nil?(ready.back);
noc
let
  AppendNil(Reverse(q.back));
  ready = when Nil?(q.front) then Q(Reverse(q.back), Nil@<T>) else q;
tel

opaque function Dequeue(q: QueueState<Message>)
returns (next: QueueState<Message>; item: Option);
con
  guarantee "dequeue contents" Contents(next) = Rest(Contents(q));
  guarantee "oldest item" item = Front(Contents(q));
noc
var ready: QueueState<Message>;
let
  ready = Normalize(q);
  next = Q(Rest(ready.front), ready.back);
  item = Front(ready.front);
tel

opaque function Step(q: QueueState<Message>; action: Action; x: Message)
returns (next: QueueState<Message>; item: Option);
con
  guarantee "step contents" Contents(next) = NextList(Contents(q), action, x);
  guarantee "step reply" item = Reply(Contents(q), action);
noc
let
  match action with
  | Idle:
    next = q;
    item = None;
  | DoEnqueue:
    next = Enqueue(q, x);
    item = None;
  | DoDequeue:
    (next, item) = Dequeue(q);
  end
tel

node Queue(action: Action; x: Message) returns (item: Option);
var
  state, before: QueueState<Message>;
  expected, expected_before: List<Message>;
let
  before = Q(Nil@<Message>, Nil@<Message>) -> pre state;
  (state, item) = Step(before, action, x);
  expected_before = Nil@<Message> -> pre expected;
  expected = NextList(expected_before, action, x);
  check "FIFO contents" Contents(state) = expected;
  check "FIFO reply" item = Reply(expected_before, action);
tel
```

Run Kind 2 with both modular and compositional analysis enabled.

```bash
kind2 --modular true --compositional true 16_two_list_queue.lus
```

{{< callout >}}
**Why use both analysis modes?**

With `--compositional true`, Kind 2 can use the guarantees of `Step`
when checking `Queue`. Proving the two checks in `Queue` this way
still leaves us to show that `Step` meets those guarantees.
Adding `--modular true` asks Kind 2 to check each component against
its own contract, including the lemmas.
{{< /callout >}}

When reading the results, look for the guarantees of each operation
and both lemmas in addition to the two checks in `Queue`.

See [Lemmas]({{< relref "/inputs-and-outputs/lustre#lemmas" >}}) and
[Compositional and Modular Analysis]({{< relref "/lucent-primer#compositional-and-modular-analysis" >}}).
