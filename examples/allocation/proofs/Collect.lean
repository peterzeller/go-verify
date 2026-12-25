-- Import the translated Go program, including its contract.
import Generated.examples.allocation.Collect
-- Make the common Go verification definitions available without a `GV.` prefix.
open GV
-- Make heap-model definitions such as `World`, `Slice` and `TotalCorrect` available.
open GV.Mem

-- Allow enough elaboration work for the whole proof; this is a resource limit.
set_option maxHeartbeats 1500000

/-
Collect copies xs by starting with an empty buf and appending one element at a time.
Its contract requires len(xs) <= 1024 and borrows read permission for xs. It promises
an independently writable result of the same length, with the same elements.

Some names used in the conditions below:
  * loop1_index is the number of input elements already processed, a natural number.
  * buf.size and buf.capacity describe the current output slice.
  * loop1_inv3 says buf.size = loop1_index.
  * loop1_inv4 contains read safety and element equality for the copied prefix.
    `h.1` selects the first part of a conjunction; `h.2` selects the second part.
  * loop1_full gives full write permission for buf, including its spare capacity.
  * loop1_share preserves the borrowed amount of permission for each input location.
  * loop1_apart says the buffer's capacity region and the input region are disjoint.
  * world.own location is a permission share: positive permits reading; one permits
    writing. world.heap location is the encoded value at that location.
  * buf.at i is a location in the backing array, including the slice's offset.
  * Mem.dec decodes a stored value; Mem.enc encodes a value for storage.
  * `↑n` converts a natural number n to an integer where the goal requires one.

There are 23 conditions after go_mem_vcs unfolds this particular program and
simplifies its expression layer. Each has a separate `case` below. These are proof
obligations, not 23 different executions of the Go function.

The local tactics have small, specific jobs:
  * omega proves integer and natural-number arithmetic from the current facts.
  * go_mem_access proves a permission fact, following existing borrows, allocations,
    stores and frames. A frame records what an operation leaves unchanged.
  * go_mem_value rewrites heap reads using a store or an allocation, excluding
    unrelated locations with the available bounds and separation facts.
All of these tactics construct proof terms that Lean's kernel checks.
-/

-- Prove total correctness: safe, terminating execution and the promised results.
theorem verified : TotalCorrect program := by
  -- Translate the program's correctness target into the 23 named conditions.
  go_mem_vcs program

  -- 1/23: On loop entry, the measure len(xs) - 0 must be nonnegative.
  case loop1.bound =>
    -- A slice length is a natural number, so its integer value is nonnegative.
    omega

  -- 2/23: Allocating the initial empty buffer preserves every borrowed input share.
  -- TODO: Why can't this be done as part of the general soundness of the proof method?
  case loop1.init_share =>
    -- Choose an arbitrary location and evidence that it belongs to the input.
    intro location covered
    -- An allocation preserves the share of an existing readable location:
    -- valid is the entry world's validity, reads supplies positivity, and shares
    -- supplies the lower bound on ownership that must survive the allocation.
    exact World.alloc_keeps_part valid (reads location covered) (shares location covered)

  -- 3/23: Reading the next range-loop element xs[loop1_index] must be safe.
  case x.safe =>
    -- The loop guard supplies the index bound; the remaining goal is read permission.
    refine ⟨loop1_continue, ?_⟩
    -- Recover positive ownership of this input slot from the preserved input borrow.
    go_mem_access

  -- 4/23: Before append, check prefix reads, the writable spare slot, and size limits.
  -- TODO: seems like this should be partly covered by general soundness of the proof method
  case x_2.safe =>
    -- Separate readability of the existing prefix from the other append conditions.
    constructor
    -- First prove that every element append might copy is readable.
    · intro i before
      -- The first part of loop1_inv4 gives buffer readability at this prefix index.
      exact (loop1_inv4.1 i before).1
    -- The remaining conjunction has three parts: in-place write, growth, word bounds.
    · refine ⟨?_, ?_, ?_⟩
      -- In the in-place branch, assume that there is a spare capacity slot.
      · intro spare
        -- That slot is inside buf's capacity region, so loop1_full permits writing it.
        -- The three region facts say buf is non-nil, the index is >= 0, and it is
        -- below capacity; spare and the slice bounds establish these facts.
        exact loop1_full _ (Slice.region_at_iff.mpr
          ⟨Slice.nil_false (by omega), by omega, by omega⟩)
      -- In the growth branch, assume the existing capacity is exhausted.
      · intro growing
        -- len(xs) <= 1024 and the loop guard keep the new length within the model's
        -- allocation limit of 134217728 elements (the simplified goal is k <= limit-1).
        omega
      -- The same small input bound keeps the incremented length below 2^63.
      · omega

  -- 5/23: With spare capacity, the actual store needs full permission for buf[k].
  case append1_room.store1.share =>
    -- Instantiate the capacity-wide write permission at the append position.
    go_mem_access

  -- 6/23: After an in-place append, the processed count k+1 stays <= len(xs).
  case append1_room.loop1.inv1 =>
    -- The iteration started with k < len(xs), which implies k+1 <= len(xs).
    omega

  -- 7/23: An in-place append preserves readability and extends prefix equality.
  case append1_room.loop1.inv4 =>
    -- Separate the safety of all prefix reads from equality of their values.
    constructor
    -- Prove safety for an arbitrary index of the enlarged prefix.
    · intro i before
      -- We need buffer readability, an input bound, and input readability, in order.
      -- The middle fact follows because i < k+1 <= len(xs).
      refine ⟨?_, by omega, ?_⟩
      -- Writing changes values but preserves ownership of the buffer's slots.
      · go_mem_access
      -- The store also preserves the borrowed ownership of input slots.
      · go_mem_access
    -- Prove equality for an arbitrary index of the enlarged prefix.
    · intro i before
      -- Split the old copied prefix from the newly appended position.
      by_cases prior : i < loop1_index
      -- An earlier position already held the corresponding input value.
      · have previous :
          (Mem.dec (loop1_world.heap (buf.at i)) : BitVec 64) =
            Mem.dec (loop1_world.heap (xs.at i)) := loop1_inv4.2 i prior
        -- The store at k leaves buf[i] unchanged when i < k. Disjointness leaves
        -- xs[i] unchanged too, so the existing equality still holds after the store.
        go_mem_value
      -- Every other index below k+1 must be precisely k.
      · have current : i = loop1_index := by omega
        -- Replace i with k so both reads name the newly appended position.
        subst i
        -- The store wrote exactly the input element just read at k. Decode that
        -- write and use separation to keep the corresponding input read unchanged.
        go_mem_value

  -- 8/23: After an in-place append, the remaining-iterations measure stays >= 0.
  case append1_room.loop1.bound =>
    -- k+1 <= len(xs) makes len(xs) - (k+1) nonnegative.
    omega

  -- 9/23: An in-place append keeps full ownership of the buffer's entire capacity.
  case append1_room.loop1.inv_full =>
    -- Choose any slot in the buffer's capacity region.
    intro location covered
    -- Replace the named post-store world by the write operation that defines it.
    rw [← store1_world_def]
    -- Writes preserve ownership, so the previous full permission still applies.
    exact World.write_keeps_full (loop1_full location covered)

  -- 10/23: An in-place append also keeps every borrowed input share.
  case append1_room.loop1.inv_share =>
    -- Choose an arbitrary borrowed input location.
    intro location covered
    -- Expose the write operation behind the named post-store world.
    rw [← store1_world_def]
    -- A write preserves the ownership lower bound recorded by loop1_share.
    exact World.write_keeps_part (loop1_share location covered)

  -- 11/23: The termination measure strictly decreases after an in-place append.
  case append1_room.loop1.decreases =>
    -- len(xs) - (k+1) < len(xs) - k follows from integer arithmetic.
    omega

  -- 12/23: In the growth branch, the new slice descriptor must have valid bounds.
  case append1_grow.buf_4.safe =>
    -- Use the allocator's capacity theorem. The generated layout tag is 16;
    -- the theorem covers every modeled runtime growth policy for that layout.
    have bounds :
        min (wordLimit - 1) (buf.size + 1) ≤ grown loop1_world 16 buf ∧
          grown loop1_world 16 buf < wordLimit := grown_bounds loop1_world 16 buf
    -- Express the 64-bit model's wordLimit as 2^63, exposing numeric bounds to omega.
    change min 9223372036854775807 (buf.size + 1) ≤ grown loop1_world 16 buf ∧
      grown loop1_world 16 buf < 9223372036854775808 at bounds
    -- Since buf.size = k < len(xs) <= 1024, the chosen capacity holds k+1 elements
    -- and is strictly below 2^63; this also implies the weaker non-strict bound.
    omega

  -- 13/23: After a growing append, the processed count k+1 stays <= len(xs).
  case append1_grow.loop1.inv1 =>
    -- The same loop guard k < len(xs) proves this in the growth branch.
    omega

  -- 14/23: The fresh backing array is readable and contains the enlarged prefix.
  case append1_grow.loop1.inv4 =>
    -- Separate read safety from equality of the copied values.
    constructor
    -- Choose an arbitrary index of the newly allocated buffer.
    · intro i before
      -- Prove its read permission, its corresponding input bound, and input permission.
      -- buf_2_size says the new buffer has length k+1, so the middle bound is arithmetic.
      refine ⟨?_, by omega, ?_⟩
      -- Allocation gives full ownership, hence read permission, of this fresh slot.
      · go_mem_access
      -- Allocation preserves ownership of existing input slots.
      · go_mem_access
    -- Check the value at any visible position in the fresh backing array.
    · intro i before
      -- Separate the copied old prefix from the one new element.
      by_cases prior : i < loop1_index
      -- The loop invariant already relates the old buffer element to the input.
      · have previous :
          (Mem.dec (loop1_world.heap (buf.at i)) : BitVec 64) =
            Mem.dec (loop1_world.heap (xs.at i)) := loop1_inv4.2 i prior
        -- For i < k, the allocation's `copied` initializer takes the old buffer
        -- value. The input's existing backing array survives allocation unchanged.
        go_mem_value
      -- The only other position in the new length k+1 is the appended position k.
      · have current : i = loop1_index := by omega
        -- Make the appended position explicit in the goal.
        subst i
        -- At k, `copied` initializes the fresh slot with the input value just read.
        -- Decode that value and retain the unchanged value in the input backing.
        go_mem_value

  -- 15/23: After a growing append, the remaining-iterations measure stays >= 0.
  case append1_grow.loop1.bound =>
    -- The guard again gives k+1 <= len(xs), independently of the allocation choice.
    omega

  -- 16/23: The freshly allocated buffer must be separate from the borrowed input.
  case append1_grow.loop1.inv_apart =>
    -- To prove separation, suppose a location belonged to both regions.
    intro location fresh old
    -- Membership in the new region identifies its object as the allocator's next ID.
    have freshId : location.1 = loop1_world.next := fresh.2.1.trans buf_2_id
    -- Membership in the input region gives positive ownership before allocation.
    have readable : 0 < loop1_world.own location := by go_mem_access
    -- In a valid world, a readable location must have an already allocated object ID.
    have existed : location.1 < loop1_world.next := World.held loop1_valid readable
    -- An ID cannot equal next and be strictly below next, so the overlap is impossible.
    omega

  -- 17/23: The new buffer's entire capacity must be owned with full write permission.
  case append1_grow.loop1.inv_full =>
    -- Choose any slot in the new capacity region, including any unused spare slots.
    intro location covered
    -- Allocation owns every slot of the new object in full. Region membership
    -- and buf_2_id identify this location as belonging to that object.
    exact World.alloc_new_full (covered.2.1.trans buf_2_id)

  -- 18/23: Allocating a larger buffer preserves all borrowed input shares.
  case append1_grow.loop1.inv_share =>
    -- Choose an arbitrary location in the borrowed input region.
    intro location covered
    -- Validity and positive input ownership establish that this is an existing
    -- object, whose borrowed amount loop1_share says the allocation must preserve.
    exact World.alloc_keeps_part loop1_valid (by go_mem_access) (loop1_share location covered)

  -- 19/23: The termination measure also strictly decreases after a growing append.
  case append1_grow.loop1.decreases =>
    -- Allocation does not alter len(xs); increasing k by one decreases the difference.
    omega

  -- 20/23: On return, writable result elements and borrowed input elements are separate.
  case ensures_apart =>
    -- Choose a visible result location; the goal is that it is outside the input.
    intro location covered
    -- The visible prefix lies inside the capacity region: their lower bounds are
    -- both zero, and k = buf.size <= buf.capacity proves the upper-bound inclusion.
    have inCapacity : buf.region 0 (↑buf.capacity) location :=
      Slice.region_mono covered (by simp) (by simp only [Int.toNat_natCast]; omega)
    -- Apply the loop invariant's separation for that larger capacity region.
    exact loop1_apart location inCapacity

  -- 21/23: Return the promised full write permission for every visible result element.
  case ensures_full =>
    -- Choose an arbitrary location among the result's k visible elements.
    intro location covered
    -- Enlarge the visible region to the capacity region, which the invariant owns.
    -- simp resolves the casts; omega uses buf.size = k and buf.size <= buf.capacity.
    have inCapacity : buf.region 0 (↑buf.capacity) location :=
      Slice.region_mono covered (by simp) (by simp only [Int.toNat_natCast]; omega)
    -- Specialize the invariant's full ownership to this result location.
    exact loop1_full location inCapacity

  -- 22/23: The result length equals the input length.
  case ensures1 =>
    -- The invariant gives k <= len(xs), while the exit condition denies k < len(xs).
    -- Therefore k = len(xs); buf.size = k has already been substituted in this goal.
    omega

  -- 23/23: All reads in the final elementwise postcondition are safe and values agree.
  case ensures2 =>
    -- Separate read safety of the quantified postcondition from its value equality.
    constructor
    -- For safety, choose an index within the input length.
    · intro i before
      -- At loop exit, k = len(xs), so the same index lies within the output prefix.
      have inBuffer : i < loop1_index := by omega
      -- Supply the output bound, then output and input read permissions, in order.
      refine ⟨⟨inBuffer, ?_⟩, ?_⟩
      -- back_pos gives positive returned ownership on either returned region.
      -- Or.inr selects the result region; the tuple proves non-nilness and its bounds.
      · exact back_pos _ (Or.inr (Slice.region_at_iff.mpr
          ⟨Slice.nil_false (by omega), by omega, by omega⟩))
      -- Or.inl instead selects the borrowed input region, returned to the caller.
      -- Its region membership follows from this index's input bound.
      · exact back_pos _ (Or.inl (Slice.region_at_iff.mpr
          ⟨Slice.nil_false (by omega), by omega, by omega⟩))
    -- For equality, choose any input index again.
    · intro i before
      -- loop1_inv4.2 is prefix equality; k = len(xs) makes it cover the whole input.
      exact loop1_inv4.2 i (by omega)
