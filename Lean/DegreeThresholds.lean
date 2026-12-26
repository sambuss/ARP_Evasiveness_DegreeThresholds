import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Sublists
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Evasiveness of degree thresholds

The main statements are degree_threshold_evasive and degree_threshold_all_queries.
For the sharp certificate bound see atLeastDegree_certificate and degree_threshold_sharp.
The argument uses only mathlib, including for the cyclic fixed-point lemma.
-/

/-! # Adaptive decision trees and distinct queries -/

namespace Evasiveness

open Finset

/-- The children at a query encode the two possible answers, absent and present. -/
inductive Tree (E : Type)
  | leaf (value : Bool)
  | query (edge : E) (no yes : Tree E)

variable {E : Type}

def Tree.depth : Tree E → ℕ
  | .leaf _ => 0
  | .query _ no yes => max no.depth yes.depth + 1

def Tree.eval [DecidableEq E] (t : Tree E) (S : Finset E) : Bool :=
  match t with
  | .leaf b => b
  | .query e no yes => if e ∈ S then yes.eval S else no.eval S

def Evasive [DecidableEq E] [Fintype E] (f : Finset E → Bool) : Prop :=
  ∀ t : Tree E, (∀ S, t.eval S = f S) → Fintype.card E ≤ t.depth

variable [DecidableEq E]

/-! ## From depth to an actual input

Pruning repeated questions gets rid of branches that cannot occur. Its
deepest path is realized by an input, and every vertex on that path asks
about a distinct edge.
-/

def Tree.asked (t : Tree E) (S : Finset E) : Finset E :=
  match t with
  | .leaf _ => ∅
  | .query e no yes => insert e (if e ∈ S then yes.asked S else no.asked S)

private def Tree.prune (t : Tree E) (known vals : Finset E) : Tree E :=
  match t with
  | .leaf b => .leaf b
  | .query e no yes =>
    if e ∈ known then
      if e ∈ vals then yes.prune known vals else no.prune known vals
    else
      .query e (no.prune (insert e known) (vals.erase e))
        (yes.prune (insert e known) (insert e vals))

private def agrees (K A S : Finset E) := ∀ i ∈ K, i ∈ S ↔ i ∈ A

private theorem Tree.eval_prune (t : Tree E) (K A S : Finset E)
    (h : agrees K A S) : (t.prune K A).eval S = t.eval S := by
  induction t generalizing K A with
  | leaf b => rfl
  | query e no yes ihNo ihYes =>
    by_cases he : e ∈ K
    · by_cases ha : e ∈ A
      · simp only [prune, he, ha, eval, (h e he).mpr ha, if_true, ihYes K A h]
      · simp only [prune, he, ha, eval, (h e he).not.mpr ha, if_false, if_true, ihNo K A h]
    by_cases hs : e ∈ S
    · simp only [prune, he, eval, hs, if_true, if_false]
      apply ihYes
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simp [hs]
      · have ine : i ≠ e := by rintro rfl; contradiction
        simp [ine, h i hi]
    · simp only [prune, he, eval, hs, if_true, if_false]
      apply ihNo
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simp [hs]
      · have ine : i ≠ e := by rintro rfl; contradiction
        simp [ine, h i hi]

private theorem asked_step {K : Finset E} {e : E} (he : e ∉ K) (R : Finset E) :
    (R \ insert e K).card + 1 ≤ (insert e R \ K).card := by
  have hnew : e ∉ R \ insert e K := by simp
  rw [← card_insert_of_not_mem hnew]
  refine card_le_card (insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨mem_insert_self _ _, he⟩, ?_⟩)
  exact sdiff_subset_sdiff (subset_insert _ _) (subset_insert _ _)

private theorem Tree.prune_witness (t : Tree E) (K A : Finset E) :
    ∃ S, agrees K A S ∧ (t.prune K A).depth ≤ (t.asked S \ K).card := by
  induction t generalizing K A with
  | leaf b => exact ⟨A, fun _ _ => Iff.rfl, Nat.zero_le _⟩
  | query e no yes ihNo ihYes =>
    by_cases he : e ∈ K
    · by_cases ha : e ∈ A
      · obtain ⟨S, h, hle⟩ := ihYes K A
        refine ⟨S, h, ?_⟩
        simp only [prune, asked, he, ha, (h e he).mpr ha, if_true]
        exact hle.trans (card_le_card (sdiff_subset_sdiff (subset_insert _ _) Subset.rfl))
      · obtain ⟨S, h, hle⟩ := ihNo K A
        refine ⟨S, h, ?_⟩
        simp only [prune, asked, he, ha, (h e he).not.mpr ha, if_false, if_true]
        exact hle.trans (card_le_card (sdiff_subset_sdiff (subset_insert _ _) Subset.rfl))
    rcases le_total (no.prune (insert e K) (A.erase e)).depth
        (yes.prune (insert e K) (insert e A)).depth with hmax | hmax
    · obtain ⟨S, h, hle⟩ := ihYes (insert e K) (insert e A)
      have hs : e ∈ S := (h e (mem_insert_self _ _)).mpr (mem_insert_self _ _)
      refine ⟨S, ?_, ?_⟩
      · intro i hi
        have ine : i ≠ e := by rintro rfl; contradiction
        simpa [ine] using h i (mem_insert_of_mem hi)
      · simp only [prune, he, depth, max_eq_right hmax, asked, hs, if_false, if_true]
        exact (Nat.succ_le_succ hle).trans (asked_step he _)
    · obtain ⟨S, h, hle⟩ := ihNo (insert e K) (A.erase e)
      have hs : e ∉ S := (h e (mem_insert_self _ _)).not.mpr (not_mem_erase _ _)
      refine ⟨S, ?_, ?_⟩
      · intro i hi
        have ine : i ≠ e := by rintro rfl; contradiction
        simpa [ine] using h i (mem_insert_of_mem hi)
      · simp only [prune, he, depth, max_eq_left hmax, asked, hs, if_false]
        exact (Nat.succ_le_succ hle).trans (asked_step he _)

/-- The operational consequence of evasiveness, including for trees that
repeat queries. There is a single input on which every edge is queried. -/
theorem Evasive.must_query_all [Fintype E] {f : Finset E → Bool} (hf : Evasive f)
    (t : Tree E) (ht : ∀ S, t.eval S = f S) : ∃ S, t.asked S = univ := by
  have h := hf (t.prune ∅ ∅)
    (fun S => (t.eval_prune ∅ ∅ S (by simp [agrees])).trans (ht S))
  obtain ⟨S, _, hS⟩ := t.prune_witness ∅ ∅
  refine ⟨S, eq_of_subset_of_card_le (subset_univ _) ?_⟩
  simpa using h.trans hS


end Evasiveness

/-! # The exhaustive upper bound -/

namespace Evasiveness
open Finset

section Exhaustive

variable {E : Type} [DecidableEq E]

/-- Query the list in order, processing the answers at the leaves. -/
def Tree.exhaust : List E → (Finset E → Bool) → Tree E
  | [], f => .leaf (f ∅)
  | e :: es, f => .query e (exhaust es f) (exhaust es (fun T => f (insert e T)))

theorem Tree.exhaust_depth (es : List E) (f : Finset E → Bool) :
    (exhaust es f).depth = es.length := by
  induction es generalizing f <;> simp [exhaust, depth, *]

theorem Tree.exhaust_eval (es : List E) (f : Finset E → Bool) (S : Finset E) :
    (exhaust es f).eval S = f (es.toFinset ∩ S) := by
  induction es generalizing f with
  | nil => simp [exhaust,eval]
  | cons e es ih =>
    simp only [exhaust,eval,ih,List.toFinset_cons]
    by_cases he : e ∈ S
    · rw [if_pos he, insert_inter_of_mem he]
    · rw [if_neg he, insert_inter_of_not_mem he]

/-- Every function has a correct tree of depth equal to the number
of possible queries. -/
theorem exists_full_tree [Fintype E] (f : Finset E → Bool) :
    ∃ t : Tree E, (∀ S, t.eval S = f S) ∧ t.depth = Fintype.card E := by
  exact ⟨Tree.exhaust univ.toList f, by simp [Tree.exhaust_eval],
    by simp [Tree.exhaust_depth]⟩

end Exhaustive

end Evasiveness

/-!
# A matching on rejected inputs

A shallow decision tree partitions its rejected inputs into pairs differing
in one edge. A split is always ordered with absent edges on the left, present
edges on the right. This makes it impossible to go from left to right by
deleting edges. No monotonicity assumption is needed.
-/

namespace Evasiveness

open Finset

inductive Matched {E : Type} [DecidableEq E] : Finset (Finset E) → Prop
  | empty : Matched ∅
  | pair (s : Finset E) (e : E) (he : e ∉ s) : Matched {s, insert e s}
  | split (A B : Finset (Finset E)) (ha : Matched A) (hb : Matched B)
      (h : ∀ a ∈ A, ∀ b ∈ B, ¬ b ⊆ a) : Matched (A ∪ B)

variable {E : Type} [DecidableEq E]

/-- The subcube with present edges `fixed`, free edges `free`, and all
remaining edges absent. -/
private def cube (fixed free : Finset E) : Finset (Finset E) :=
  free.powerset.image (fun S => fixed ∪ S)

private theorem cube_insert (fixed free : Finset E) (e : E) :
    cube fixed (insert e free) = cube fixed free ∪ cube (insert e fixed) free := by
  simp only [cube, powerset_insert, image_union, image_image, Function.comp_def,
    insert_union, union_insert]

private theorem cube_present {fixed free T : Finset E} {e : E}
    (h : T ∈ cube fixed free) (he : e ∈ fixed) : e ∈ T := by
  obtain ⟨S, _, rfl⟩ := mem_image.mp h
  exact mem_union_left _ he

private theorem cube_absent {fixed free T : Finset E} {e : E}
    (h : T ∈ cube fixed free) (hf : e ∉ fixed) (he : e ∉ free) : e ∉ T := by
  obtain ⟨S, hS, rfl⟩ := mem_image.mp h
  exact fun hm => (mem_union.mp hm).elim hf (not_mem_mono (mem_powerset.mp hS) he)

private theorem matched_cube (fixed free : Finset E)
    (hd : Disjoint fixed free) (h : free.Nonempty) : Matched (cube fixed free) := by
  induction free using Finset.induction_on generalizing fixed with
  | empty => exact (not_nonempty_empty h).elim
  | @insert e free he ih =>
    have hf : e ∉ fixed := disjoint_right.mp hd (mem_insert_self _ _)
    have hd' := disjoint_of_subset_right (subset_insert e free) hd
    rw [cube_insert]
    by_cases hfree : free = ∅
    · subst free
      simpa [cube] using Matched.pair fixed e hf
    have hn := nonempty_iff_ne_empty.mpr hfree
    refine Matched.split _ _ (ih fixed hd' hn)
      (ih (insert e fixed) (disjoint_insert_left.mpr ⟨he, hd'⟩) hn) ?_
    intro a ha b hb hba
    exact cube_absent ha hf he (hba (cube_present hb (mem_insert_self _ _)))

private theorem Tree.matched_restrict (t : Tree E) (fixed free : Finset E)
    (hd : Disjoint fixed free) (h : t.depth < free.card) :
    Matched ((cube fixed free).filter fun S => t.eval S = false) := by
  induction t generalizing fixed free with
  | leaf b =>
    cases b
    · simpa [eval] using matched_cube fixed free hd (card_pos.mp h)
    · simpa [eval] using Matched.empty (E := E)
  | query e no yes ihNo ihYes =>
    change max no.depth yes.depth + 1 < free.card at h
    by_cases he : e ∈ free
    · let rem := free.erase e
      have hr : e ∉ rem := not_mem_erase _ _
      have hc : rem.card = free.card - 1 := card_erase_of_mem he
      have hf := disjoint_right.mp hd he
      have hd' : Disjoint fixed rem := disjoint_of_subset_right (erase_subset _ _) hd
      rw [← show insert e rem = free from insert_erase he, cube_insert, filter_union]
      refine Matched.split _ _ ?_ ?_ ?_
      · convert ihNo fixed rem hd' (by omega) using 1
        apply filter_congr
        intro S hS
        simp [eval, cube_absent hS hf hr]
      · convert ihYes (insert e fixed) rem
          (disjoint_insert_left.mpr ⟨hr, hd'⟩) (by omega) using 1
        apply filter_congr
        intro S hS
        simp [eval, cube_present hS (mem_insert_self _ _)]
      · intro a ha b hb hba
        exact cube_absent (mem_filter.mp ha).1 hf hr
          (hba (cube_present (mem_filter.mp hb).1 (mem_insert_self _ _)))
    · by_cases hf : e ∈ fixed
      · convert ihYes fixed free hd (by omega) using 1
        apply filter_congr
        intro S hS
        simp [eval, cube_present hS hf]
      · convert ihNo fixed free hd (by omega) using 1
        apply filter_congr
        intro S hS
        simp [eval, cube_absent hS hf he]

/-- Every tree of depth below the number of possible edges admits an
ordered matching of all its rejected inputs. -/
theorem Tree.matched_no [Fintype E] (t : Tree E) (h : t.depth < Fintype.card E) :
    Matched (univ.filter fun S => t.eval S = false) := by
  simpa [cube] using t.matched_restrict ∅ univ (by simp) (by simpa using h)

end Evasiveness

/-!
# The signs of the augmented simplicial boundary

Ordering the ground set orients every face, including the empty face.
A permutation changes a face's orientation by the sign of its inversions,
even when the permutation moves the face to another face.
-/

namespace Evasiveness
open Finset

variable {E : Type}

/-- The sign of a face in the alternating sum. -/
def parity (s : Finset E) : ℤ := (-1 : ℤ) ^ s.card

theorem parity_erase [DecidableEq E] {s : Finset E} {e : E} (he : e ∈ s) :
    parity (s.erase e) = -parity s := by
  rw [parity, parity, ← card_erase_add_one he, pow_succ, mul_neg_one, neg_neg]

variable [LinearOrder E]

private def beforeSign (a b : E) : ℤ := if a < b then -1 else 1

/-- Delete the vertex at zero-based position i with sign (-1)^i. -/
def orient (s : Finset E) (e : E) : ℤ := ∏ a ∈ s, beforeSign a e

private def inversion (σ : Equiv.Perm E) (a b : E) : ℤ :=
  if a < b ∧ σ b < σ a then -1 else 1

/-- Each inverted pair contributes a factor of -1 exactly once. -/
def orientation (σ : Equiv.Perm E) (s : Finset E) : ℤ :=
  ∏ a ∈ s, ∏ b ∈ s, inversion σ a b

theorem orient_sq (s : Finset E) (e : E) : orient s e * orient s e = 1 := by
  rw [orient, ← prod_mul_distrib]
  apply prod_eq_one
  intro a _
  unfold beforeSign
  split <;> decide

theorem orientation_sq (σ : Equiv.Perm E) (s : Finset E) :
    orientation σ s * orientation σ s = 1 := by
  rw [orientation, ← prod_mul_distrib]
  apply prod_eq_one
  intro a _
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro b _
  unfold inversion
  split <;> decide

theorem orient_anti {s : Finset E} {e f : E} (he : e ∈ s) (hf : f ∈ s) (hne : e ≠ f) :
    orient s e * orient (s.erase e) f = -(orient s f * orient (s.erase f) e) := by
  have h : beforeSign f e = -beforeSign e f := by
    rcases lt_or_gt_of_ne hne with h | h
    · simp [beforeSign, h, lt_asymm h]
    · simp [beforeSign, h, lt_asymm h]
  unfold orient
  rw [← mul_prod_erase s (fun a => beforeSign a e) hf,
    ← mul_prod_erase s (fun a => beforeSign a f) he, h]
  ring

private theorem inversion_pair (σ : Equiv.Perm E) {e f : E} (hne : f ≠ e) :
    inversion σ e f * inversion σ f e = beforeSign f e * beforeSign (σ f) (σ e) := by
  rcases lt_or_gt_of_ne hne with h | h <;>
    rcases lt_or_gt_of_ne (σ.injective.ne hne) with g | g <;>
    simp [inversion, beforeSign, h, lt_asymm h, g, lt_asymm g]

private theorem orientation_step (σ : Equiv.Perm E) {s : Finset E} {e : E} (he : e ∈ s) :
    orientation σ s = orient s e * orient (s.map σ.toEmbedding) (σ e) *
      orientation σ (s.erase e) := by
  have row : (∏ a ∈ s, inversion σ e a) = ∏ a ∈ s.erase e, inversion σ e a := by
    rw [← mul_prod_erase s (inversion σ e) he]
    simp [inversion]
  have col (a : E) : (∏ b ∈ s, inversion σ a b) =
      inversion σ a e * ∏ b ∈ s.erase e, inversion σ a b :=
    (mul_prod_erase s (inversion σ a) he).symm
  have signs : (∏ a ∈ s.erase e, inversion σ e a * inversion σ a e) =
      orient s e * orient (s.map σ.toEmbedding) (σ e) := by
    unfold orient
    rw [prod_map, ← prod_mul_distrib, ← mul_prod_erase s
      (fun a => beforeSign a e * beforeSign (σ.toEmbedding a) (σ e)) he]
    simp only [Equiv.coe_toEmbedding, beforeSign, lt_self_iff_false, if_false, one_mul]
    exact prod_congr rfl fun _ ha => inversion_pair σ (mem_erase.mp ha).1
  unfold orientation
  rw [← mul_prod_erase s (fun a => ∏ b ∈ s, inversion σ a b) he, row]
  conv_lhs =>
    rhs
    arg 2
    ext a
    rw [col a]
  rw [prod_mul_distrib, ← mul_assoc, ← prod_mul_distrib, signs]

/-- Permuting a face and then taking its boundary agrees in sign with
taking its boundary and then permuting the resulting faces. -/
theorem orientation_erase (σ : Equiv.Perm E) {s : Finset E} {e : E} (he : e ∈ s) :
    orient s e * orientation σ (s.erase e) =
      orientation σ s * orient (s.map σ.toEmbedding) (σ e) := by
  rw [orientation_step σ he, mul_right_comm, mul_assoc (orient s e), orient_sq, mul_one]

end Evasiveness

/-!
# Simplicial boundary on families of inputs

Rows index sources. If a family contains every intermediate input between
two comparable members, both ways of deleting two edges stay in the family
and contribute opposite signs. This includes the deletion from a singleton
to the empty input (the augmented boundary).
-/

namespace Evasiveness

open Finset

variable {E : Type} [LinearOrder E]

/-- Coefficient of the target t in the boundary of s. -/
def bd (s t : Finset E) : ℤ :=
  ∑ e ∈ s, if s.erase e = t then orient s e else 0

theorem bd_nonzero {s t : Finset E} (h : bd s t ≠ 0) :
    ∃ e ∈ s, s.erase e = t := by
  by_contra! hn
  exact h (sum_eq_zero fun e he => if_neg (hn e he))

theorem bd_subset {s t : Finset E} (h : bd s t ≠ 0) : t ⊆ s := by
  obtain ⟨e, _, rfl⟩ := bd_nonzero h
  exact erase_subset _ _

@[simp] theorem bd_self (s : Finset E) : bd s s = 0 := by
  by_contra h
  obtain ⟨e, he, hdel⟩ := bd_nonzero h
  exact (erase_ssubset he).ne hdel

theorem bd_erase {s : Finset E} {e : E} (he : e ∈ s) :
    bd s (s.erase e) = orient s e := by
  rw [bd, sum_eq_single_of_mem e he, if_pos rfl]
  intro f hf hne
  exact if_neg (fun h => hne ((erase_inj s hf).mp h))

/-- Relabelling either endpoint of a boundary term introduces exactly
the corresponding change of orientation. -/
theorem bd_map (σ : Equiv.Perm E) (s t : Finset E) :
    bd s t * orientation σ t =
      orientation σ s * bd (s.map σ.toEmbedding) (t.map σ.toEmbedding) := by
  rw [bd, bd, sum_map, sum_mul, mul_sum]
  refine sum_congr rfl fun e he => ?_
  simp only [← map_erase, (map_injective σ.toEmbedding).eq_iff]
  by_cases h : s.erase e = t
  · subst t
    rw [if_pos rfl, if_pos rfl]
    exact orientation_erase σ he
  · simp [h]

/-- Expand via the first deletion. When the intermediate input lies
outside F its second boundary coefficient is necessarily zero. -/
private theorem bd_square_expand {F : Finset (Finset E)}
    (hF : ∀ a ∈ F, ∀ b ∈ F, ∀ c : Finset E, a ⊆ c → c ⊆ b → c ∈ F)
    {s t : Finset E} (hs : s ∈ F) (ht : t ∈ F) :
    ∑ u ∈ F, bd s u * bd u t = ∑ e ∈ s, orient s e * bd (s.erase e) t := by
  conv_lhs =>
    arg 2
    ext u
    rw [bd, sum_mul]
  simp only [ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_ite_eq]
  split
  · rfl
  · rename_i h
    have hz : bd (s.erase e) t = 0 := by
      by_contra hne
      exact h (hF t ht s hs _ (bd_subset hne) (erase_subset _ _))
    rw [hz, mul_zero]

theorem bd_square {F : Finset (Finset E)}
    (hF : ∀ a ∈ F, ∀ b ∈ F, ∀ c : Finset E, a ⊆ c → c ⊆ b → c ∈ F)
    {s t : Finset E} (hs : s ∈ F) (ht : t ∈ F) :
    ∑ u ∈ F, bd s u * bd u t = 0 := by
  rw [bd_square_expand hF hs ht]
  let v (e f : E) := if f ≠ e then
    if (s.erase e).erase f = t then orient s e * orient (s.erase e) f else 0
    else 0
  have hv : (∑ e ∈ s, orient s e * bd (s.erase e) t) = ∑ e ∈ s, ∑ f ∈ s, v e f := by
    refine sum_congr rfl fun e _ => ?_
    rw [bd, ← filter_ne', sum_filter, mul_sum]
    simp only [v, mul_ite, mul_zero, filter_ne']
  rw [hv]
  have hz : (∑ e ∈ s, ∑ f ∈ s, v e f) = -(∑ e ∈ s, ∑ f ∈ s, v e f) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun e he => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun f hf => ?_
    by_cases h : f = e
    · simp [v, h]
    simp only [v, if_pos h, if_pos (Ne.symm h), erase_right_comm (a := f) (b := e)]
    split
    · exact orient_anti hf he h
    · simp
  omega

end Evasiveness

/-!
# A contraction for an ordered union

All matrices have the same finite index set. Restricting to a family just
zeros the other rows and columns. A pair of contractions on diagonal blocks
can be corrected to a contraction on the union when the differential is
block triangular. The argument is over the integers.
-/

namespace Evasiveness.Chains
open Finset Matrix

variable {X : Type} [DecidableEq X]
abbrev Mat (X : Type) := Matrix X X ℤ

def box (A B : Finset X) (M : Mat X) : Mat X :=
  Matrix.of fun i j => if i ∈ A ∧ j ∈ B then M i j else 0

def proj (A : Finset X) : Mat X := box A A 1

def Inside (A B : Finset X) (M : Mat X) : Prop :=
  ∀ i j, M i j ≠ 0 → i ∈ A ∧ j ∈ B

variable {A B C T : Finset X} {M N : Mat X}

theorem inside_box (A B : Finset X) (M : Mat X) : Inside A B (box A B M) := by
  intro i j h
  by_contra hn
  simp [box, hn] at h

omit [DecidableEq X] in
theorem Inside.add (h : Inside A B M) (g : Inside A B N) : Inside A B (M+N) := by
  intro i j hij
  by_cases hm : M i j = 0
  · exact g i j (by simpa [hm] using hij)
  exact h i j hm

omit [DecidableEq X] in
theorem Inside.sub (h : Inside A B M) (g : Inside A B N) : Inside A B (M-N) := by
  intro i j hij
  by_cases hm : M i j = 0
  · exact g i j (by simpa [hm] using hij)
  exact h i j hm

omit [DecidableEq X] in
theorem Inside.mono (h : Inside A B M) (ha : A ⊆ C) (hb : B ⊆ T) :
    Inside C T M := fun i j hij => ⟨ha (h i j hij).1, hb (h i j hij).2⟩

variable [Fintype X]

omit [DecidableEq X] in
theorem Inside.mul (h : Inside A B M) (g : Inside C T N) : Inside A T (M*N) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, _, hk⟩ := exists_ne_zero_of_sum_ne_zero hij
  exact ⟨(h i k (left_ne_zero_of_mul hk)).1, (g k j (right_ne_zero_of_mul hk)).2⟩

omit [DecidableEq X] in
theorem Inside.orth (h : Inside A B M) (g : Inside C T N) (hd : Disjoint B C) :
    M*N = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply sum_eq_zero
  intro k _
  by_contra hk
  exact disjoint_left.mp hd (h i k (left_ne_zero_of_mul hk)).2
    (g k j (right_ne_zero_of_mul hk)).1

theorem Inside.left (h : Inside A B M) : proj A * M = M := by
  ext i j
  rw [Matrix.mul_apply, sum_eq_single i]
  · by_cases hi : i ∈ A
    · simp [proj, box, hi]
    have hm : M i j = 0 := by_contra fun hh => hi (h i j hh).1
    simp [hm]
  · intro k _ hk
    simp [proj, box, Matrix.one_apply, Ne.symm hk]
  · simp

theorem Inside.right (h : Inside A B M) : M * proj B = M := by
  ext i j
  rw [Matrix.mul_apply, sum_eq_single j]
  · by_cases hj : j ∈ B
    · simp [proj, box, hj]
    have hm : M i j = 0 := by_contra fun hh => hj (h i j hh).2
    simp [hm]
  · intro k _ hk
    simp [proj, box, Matrix.one_apply, hk]
  · simp

omit [Fintype X] in
theorem proj_union (hd : Disjoint A B) : proj (A ∪ B) = proj A + proj B := by
  ext i j
  by_cases h : i = j
  · subst j
    by_cases ha : i ∈ A
    · simp [proj, box, ha, disjoint_left.mp hd ha]
    simp [proj, box, ha]
  simp [proj, box, Matrix.one_apply, h]

/-- A contraction is a homotopy from the identity to zero. -/
def Contracts (F : Finset X) (D : Mat X) : Prop :=
  ∃ H : Mat X, Inside F F H ∧ D * H + H * D = proj F

/-- The error K in a first attempt at a contraction commutes with D.
If its square vanishes, multiplying by (1 - K) removes the error. -/
theorem correct {F : Finset X} {D H K : Mat X} (hd : Inside F F D)
    (hh : Inside F F H) (hk : Inside F F K) (hdd : D*D = 0) (hkk : K*K = 0)
    (he : D*H + H*D = proj F + K) : Contracts F D := by
  have he' : K = D*H + H*D - proj F := by rw [he, add_sub_cancel_left]
  have comm : K*D = D*K := by
    rw [he', sub_mul, mul_sub, hd.left, hd.right, add_mul, mul_add,
      mul_assoc H D D, ← mul_assoc D D H, mul_assoc D H D, hdd]
    simp
  refine ⟨H - H*K, hh.sub (hh.mul hk), ?_⟩
  calc
    _ = D*H + H*D - (D*H + H*D)*K := by
      rw [mul_sub, sub_mul, add_mul, mul_assoc H K D, comm, ← mul_assoc H D K,
        ← mul_assoc D H K]
      abel
    _ = proj F := by rw [he, add_mul, hk.left, hkk, add_zero, add_sub_cancel_right]

theorem split {a b c : Mat X} (hd : Disjoint A B)
    (ha : Inside A A a) (hb : Inside B B b) (hc : Inside B A c)
    (ca : Contracts A a) (cb : Contracts B b)
    (hsq : (a+b+c)*(a+b+c) = 0) : Contracts (A ∪ B) (a+b+c) := by
  obtain ⟨x, hx, ex⟩ := ca
  obtain ⟨y, hy, ey⟩ := cb
  have la : A ⊆ A ∪ B := subset_union_left
  have lb : B ⊆ A ∪ B := subset_union_right
  have hk := (hc.mul hx).add (hy.mul hc)
  refine correct (((ha.mono la la).add (hb.mono lb lb)).add (hc.mono lb la))
    ((hx.mono la la).add (hy.mono lb lb)) (hk.mono lb la) hsq (hk.orth hk hd) ?_
  rw [proj_union hd, ← ex, ← ey]
  simp only [mul_add, add_mul, ha.orth hy hd, hb.orth hx hd.symm, hc.orth hy hd,
    hx.orth hb hd, hy.orth ha hd.symm, hx.orth hc hd]
  abel

end Evasiveness.Chains

/-!
# From ordered matchings to a contraction

Order convexity keeps both intermediate faces whenever two deletions
stay in the family. Hence the restricted boundary squares to zero.
The order on a split in the matching gives a triangular matrix.
-/

namespace Evasiveness
open Finset Chains
variable {E : Type} [LinearOrder E]

def differential (F : Finset (Finset E)) : Chains.Mat (Finset E) :=
  Chains.box F F (Matrix.of bd)

variable [Fintype E]

private theorem differential_sq {F : Finset (Finset E)}
    (hf : ∀ a ∈ F, ∀ b ∈ F, ∀ c : Finset E, a ⊆ c → c ⊆ b → c ∈ F) :
    differential F * differential F = 0 := by
  ext s t
  rw [Matrix.mul_apply, Matrix.zero_apply]
  by_cases hs : s ∈ F
  · by_cases ht : t ∈ F
    · rw [← bd_square hf hs ht, ← sum_subset (subset_univ F) (f := fun u =>
          differential F s u * differential F u t)]
      · apply sum_congr rfl
        intro u hu
        simp [differential, box, hs, ht, hu]
      · intro u _ hu
        simp [differential, box, hu]
    simp [differential, box, ht]
  simp [differential, box, hs]

private theorem pair_contracts (s : Finset E) (e : E) (he : e ∉ s) :
    Contracts {s, insert e s} (differential {s, insert e s}) := by
  let t := insert e s
  have hne : t ≠ s := fun h => he (h ▸ mem_insert_self e s : e ∈ s)
  have ht : e ∈ t := mem_insert_self e s
  have hb : bd t s = orient t e := by
    simpa only [show t.erase e = s from erase_insert he] using bd_erase ht
  let H : Mat (Finset E) :=
    Matrix.of fun i j => if i = s then if j = t then orient t e else 0 else 0
  change Contracts {s,t} (differential {s,t})
  refine ⟨H, ?_, ?_⟩
  · intro i j h
    by_cases hi : i = s <;> by_cases hj : j = t <;> simp [H, hi, hj] at *
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, sum_eq_single s,
    sum_eq_single t]
  · by_cases hi : i = s
    · subst i
      by_cases hj : j = s
      · subst j
        simp [H, differential, proj, box, hb, orient_sq]
      by_cases hjt : j = t
      · subst j
        simp [H, differential, proj, box, Matrix.one_apply, hne.symm]
      simp [H, differential, proj, box, hj, hjt]
    by_cases hit : i = t
    · subst i
      by_cases hj : j = t
      · subst j
        simp [H, differential, proj, box, hi, hb, orient_sq]
      simp [H, differential, proj, box, hi, hj, Matrix.one_apply, Ne.symm hj]
    simp [H, differential, proj, box, hi, hit]
  · intro k _ hk
    simp [H, hk]
  · simp
  · intro k _ hk
    simp [H, hk]
  · simp

omit [Fintype E] in
private theorem triangular {A B : Finset (Finset E)}
    (h : ∀ a ∈ A, ∀ b ∈ B, ¬ b ⊆ a) :
    differential (A ∪ B) = differential A + differential B + box B A (Matrix.of bd) := by
  have hd : Disjoint A B := disjoint_left.mpr fun s ha hb => h s ha s hb Subset.rfl
  ext i j
  by_cases ia : i ∈ A
  · have ib := disjoint_left.mp hd ia
    by_cases jb : j ∈ B
    · have hz : bd i j = 0 := by_contra fun hne => h i ia j jb (bd_subset hne)
      simp [differential, box, hz]
    simp [differential, box, ia, ib, jb]
  by_cases ja : j ∈ A
  · simp [differential, box, ia, ja, disjoint_left.mp hd ja]
  simp [differential, box, ia, ja]

theorem Matched.contracts {F : Finset (Finset E)} (hm : Matched F)
    (hf : ∀ a ∈ F, ∀ b ∈ F, ∀ c : Finset E, a ⊆ c → c ⊆ b → c ∈ F) :
    Contracts F (differential F) := by
  induction hm with
  | empty =>
    refine ⟨0, by simp [Inside], ?_⟩
    ext
    simp [proj, box]
  | pair s e he => exact pair_contracts s e he
  | split A B _ _ h ihA ihB =>
    have hd : Disjoint A B := disjoint_left.mpr fun s ha hb => h s ha s hb Subset.rfl
    have ca := ihA (by
      intro a ha b hb c hc hc'
      exact (mem_union.mp (hf a (mem_union_left _ ha) b (mem_union_left _ hb) c hc hc')).resolve_right
        (fun hcb => h b hb c hcb hc'))
    have cb := ihB (by
      intro a ha b hb c hc hc'
      exact (mem_union.mp (hf a (mem_union_right _ ha) b (mem_union_right _ hb) c hc hc')).resolve_left
        (fun hca => h c hca a ha hc))
    have hsq := differential_sq hf
    rw [triangular h] at hsq ⊢
    exact Chains.split hd (inside_box _ _ _) (inside_box _ _ _) (inside_box _ _ _) ca cb hsq

end Evasiveness

/-!
# The fixed point test for a cyclic group

The signed permutation on oriented faces anticommutes with the augmented
boundary. Its trace therefore vanishes whenever the boundary has a
contraction. For a shallow monotone decision tree this applies to all the
rejected inputs. The permutation need only preserve the answers, so the
tree itself may make asymmetric choices.
-/

namespace Evasiveness
open Finset

namespace Chains

variable {X : Type} [Fintype X]

def tr (M : Mat X) : ℤ := ∑ i, M i i

private theorem tr_add (M N : Mat X) : tr (M + N) = tr M + tr N := by
  simp [tr, sum_add_distrib]

private theorem tr_mul (M N : Mat X) : tr (M * N) = tr (N * M) := by
  simp only [tr, Matrix.mul_apply]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

/-- The trace of a signed symmetry vanishes on a contractible family. -/
theorem Contracts.trace_zero [DecidableEq X] {F : Finset X} {D P : Mat X}
    (hc : Contracts F D) (hp : Inside F F P) (hanti : P * D + D * P = 0) :
    tr P = 0 := by
  obtain ⟨H, _, h⟩ := hc
  calc
    tr P = tr (P * (D * H + H * D)) := by rw [h, hp.right]
    _ = tr (P * D * H) + tr (P * H * D) := by rw [mul_add, tr_add, mul_assoc, mul_assoc]
    _ = tr ((P * D + D * P) * H) := by
      rw [add_mul, tr_add, tr_mul (P * H) D, mul_assoc D]
    _ = 0 := by simp [hanti, tr]

end Chains

open Chains

variable {E : Type} [LinearOrder E]

/-- The permutation matrix, with orientation and alternating face signs. -/
def signedAction (F : Finset (Finset E)) (σ : Equiv.Perm E) : Mat (Finset E) :=
  Matrix.of fun s t =>
    if s ∈ F ∧ s.map σ.toEmbedding = t then parity s * orientation σ s else 0

private theorem signedAction_inside {F : Finset (Finset E)} {σ : Equiv.Perm E}
    (hinv : ∀ s, s.map σ.toEmbedding ∈ F ↔ s ∈ F) :
    Inside F F (signedAction F σ) := by
  intro s t h
  simp only [signedAction, Matrix.of_apply] at h
  split at h
  · rename_i hs
    exact ⟨hs.1, hs.2 ▸ (hinv s).mpr hs.1⟩
  exact (h rfl).elim

private theorem signed_bd (σ : Equiv.Perm E) (s t : Finset E) :
    parity s * orientation σ s * bd (s.map σ.toEmbedding) (t.map σ.toEmbedding) +
      bd s t * (parity t * orientation σ t) = 0 := by
  rw [mul_assoc (parity s), ← bd_map]
  by_cases h : bd s t = 0
  · simp [h]
  obtain ⟨e, he, rfl⟩ := bd_nonzero h
  rw [parity_erase he]
  ring

variable [Fintype E]

/-- The boundary commutes with oriented relabelling, and changes parity. -/
theorem signedAction_anti {F : Finset (Finset E)} {σ : Equiv.Perm E}
    (hinv : ∀ s, s.map σ.toEmbedding ∈ F ↔ s ∈ F) :
    signedAction F σ * differential F + differential F * signedAction F σ = 0 := by
  ext s t
  obtain ⟨u, rfl⟩ := σ.finsetCongr.surjective t
  rw [Equiv.finsetCongr_apply, Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply,
    Matrix.mul_apply, Fintype.sum_eq_single (s.map σ.toEmbedding), Fintype.sum_eq_single u]
  · by_cases hs : s ∈ F <;> by_cases hu : u ∈ F <;>
      simp [signedAction, differential, box, hinv, hs, hu, signed_bd]
  · intro v hv
    have hne := (Finset.map_injective σ.toEmbedding).ne hv
    simp [signedAction, hne]
  · intro v hv
    simp [signedAction, Ne.symm hv]

/-- The cyclic signed sum for an arbitrary integer statistic on edge sets. -/
def fixedSum (σ : Equiv.Perm E) (f : Finset E → ℤ) : ℤ :=
  ∑ s : Finset E, if s.map σ.toEmbedding = s then parity s * orientation σ s * f s else 0

theorem fixedSum_zero_of_contracts {F : Finset (Finset E)} {σ : Equiv.Perm E}
    (hc : Contracts F (differential F)) (hinv : ∀ s, s.map σ.toEmbedding ∈ F ↔ s ∈ F) :
    fixedSum σ (fun s => if s ∈ F then 1 else 0) = 0 := by
  refine Eq.trans ?_ (hc.trace_zero (signedAction_inside hinv) (signedAction_anti hinv))
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : s ∈ F <;> simp [hs, signedAction]

/-- A shallow monotone decision tree has vanishing signed sum on its
rejected inputs fixed by any symmetry of the computed property. -/
theorem fixedSum_zero (σ : Equiv.Perm E) (t : Tree E) (h : t.depth < Fintype.card E)
    (hmono : ∀ a b, a ⊆ b → t.eval a = true → t.eval b = true)
    (hinv : ∀ s, t.eval (s.map σ.toEmbedding) = t.eval s) :
    fixedSum σ (fun s => if t.eval s then 0 else 1) = 0 := by
  let F : Finset (Finset E) := univ.filter fun s => t.eval s = false
  have hF : ∀ a ∈ F, ∀ b ∈ F, ∀ c : Finset E, a ⊆ c → c ⊆ b → c ∈ F := by
    intro _ _ b hb c _ hcb
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    cases hc : t.eval c
    · rfl
    have hfalse := (mem_filter.mp hb).2
    rw [hmono c b hcb hc] at hfalse
    contradiction
  have hperm : ∀ s, s.map σ.toEmbedding ∈ F ↔ s ∈ F := by simp [F, hinv]
  have he : (fun s => if t.eval s then (0 : ℤ) else 1) =
      (fun s => if s ∈ F then 1 else 0) := by
    funext s
    cases hs : t.eval s <;> simp [F, hs]
  rw [he]
  exact fixedSum_zero_of_contracts ((t.matched_no h).contracts hF) hperm

end Evasiveness

/-!
# From orientations to orbit counts

On an invariant set the orientation is the ordinary sign of the restricted
permutation. Multiplying by the parity of its cardinality leaves a factor
of -1 per cycle, including singleton cycles.
-/

namespace Evasiveness
open Finset Equiv Equiv.Perm

variable {E : Type} [LinearOrder E]

private theorem orientation_remove (σ : Equiv.Perm E) {s : Finset E} {e : E}
    (he : e ∈ s) :
    orientation σ s = orient s e * orientation σ (s.erase e) *
      orient (s.map σ.toEmbedding) (σ e) := by
  rw [orientation_erase σ he, mul_assoc, orient_sq, mul_one]

private theorem orientation_congr {σ τ : Equiv.Perm E} {s : Finset E}
    (h : ∀ x ∈ s, σ x = τ x) : orientation σ s = orientation τ s := by
  induction s using Finset.induction_on with
  | empty => simp [orientation]
  | @insert x s hx ih =>
    have hm : (insert x s).map σ.toEmbedding = (insert x s).map τ.toEmbedding := by
      ext a
      simp only [mem_map, Equiv.coe_toEmbedding]
      exact exists_congr fun y => and_congr_right fun hy => by rw [h y hy]
    have hx' : x ∈ insert x s := mem_insert_self _ _
    rw [orientation_remove σ hx', orientation_remove τ hx', erase_insert hx,
      ih (fun y hy => h y (mem_insert_of_mem hy)), h x hx', hm]

/-- Interchanging two sources reverses orientation. Compare the two ways
of deleting both sources before applying the permutation. -/
private theorem orientation_swap {s : Finset E} {x y : E} (hx : x ∈ s) (hy : y ∈ s)
    (hne : x ≠ y) (σ : Equiv.Perm E) (hs : s.map σ.toEmbedding = s) :
    orientation (σ * swap x y) s = -orientation σ s := by
  let ρ := σ * swap x y
  have hrx : ρ x = σ y := by simp [ρ]
  have hry : ρ y = σ x := by simp [ρ]
  have hm : s.map ρ.toEmbedding = s := by
    apply map_eq_of_subset
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
    have hbs : swap x y b ∈ s := by
      rw [swap_apply_def]
      split_ifs <;> assumption
    exact hs ▸ (mem_map.mpr ⟨swap x y b, hbs, rfl⟩ : ρ b ∈ s.map σ.toEmbedding)
  have he : orientation ρ ((s.erase x).erase y) = orientation σ ((s.erase x).erase y) := by
    apply orientation_congr
    intro z hz
    obtain ⟨hzy, hz'⟩ := mem_erase.mp hz
    rw [show ρ z = σ (swap x y z) from rfl, swap_apply_of_ne_of_ne (mem_erase.mp hz').1 hzy]
  change orientation ρ s = _
  rw [orientation_remove ρ hx, orientation_remove σ hy,
    orientation_remove ρ (mem_erase.mpr ⟨hne.symm, hy⟩ : y ∈ s.erase x),
    orientation_remove σ (mem_erase.mpr ⟨hne, hx⟩ : x ∈ s.erase y),
    he, erase_right_comm (a := x) (b := y), map_erase, map_erase, hm, hs,
    Equiv.coe_toEmbedding, Equiv.coe_toEmbedding, hrx, hry]
  simp only [← mul_assoc]
  rw [orient_anti hx hy hne]
  ring

theorem orientation_sign (σ : Equiv.Perm E) {s : Finset E} (τ : Equiv.Perm ↥s)
    (h : ∀ x : ↥s, σ x = (τ x).val) :
    orientation σ s = (Equiv.Perm.sign τ : ℤ) := by
  induction τ using Equiv.Perm.swap_induction_on' generalizing σ with
  | one =>
    have hfix : ∀ x ∈ s, σ x = x := fun x hx => h ⟨x,hx⟩
    rw [sign_one, Units.val_one]
    clear h
    induction s using Finset.induction_on with
    | empty => simp [orientation]
    | @insert x s hx ih =>
      have hm : (insert x s).map σ.toEmbedding = insert x s := by
        apply map_eq_of_subset
        intro a ha
        obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
        simpa [hfix b hb] using hb
      have hx' : x ∈ insert x s := mem_insert_self _ _
      rw [orientation_remove σ hx', hm, hfix x hx', erase_insert hx,
        ih (fun y hy => hfix y (mem_insert_of_mem hy)), mul_one, orient_sq]
  | mul_swap τ x y hne ih =>
    let ρ := σ * swap x.val y.val
    have hr : ∀ z : ↥s, ρ z = (τ z).val := by
      intro z
      have hz : (swap x y z).val = swap x.val y.val z.val := by
        simp only [swap_apply_def, Subtype.val_inj]
        split_ifs <;> rfl
      have h' := h (swap x y z)
      rw [mul_apply, swap_apply_self, hz] at h'
      exact h'
    have hm : s.map ρ.toEmbedding = s := by
      apply map_eq_of_subset
      intro a ha
      obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
      change ρ b ∈ s
      rw [show ρ b = (τ ⟨b,hb⟩).val from hr ⟨b,hb⟩]
      exact (τ ⟨b,hb⟩).property
    have hs := orientation_swap x.property y.property (Subtype.val_injective.ne hne) ρ hm
    have hr' : ρ * swap x.val y.val = σ := by rw [show ρ = _ from rfl, mul_assoc, swap_mul_self, mul_one]
    rw [hr', ih ρ hr] at hs
    rw [hs, sign_mul, sign_swap hne, mul_neg_one, Units.val_neg]

omit [LinearOrder E] in
private theorem preserves {σ : Equiv.Perm E} {s : Finset E}
    (hs : s.map σ.toEmbedding = s) (x : E) : x ∈ s ↔ σ x ∈ s := by
  have h : σ x ∈ s.map σ.toEmbedding ↔ x ∈ s := by simp [mem_map_equiv]
  rw [hs] at h
  exact h.symm

/-- The permutation induced on an invariant set. -/
def restricted (σ : Equiv.Perm E) {s : Finset E} (hs : s.map σ.toEmbedding = s) :
    Equiv.Perm ↥s :=
  σ.subtypePerm (preserves hs)

theorem orientation_restricted (σ : Equiv.Perm E) {s : Finset E}
    (hs : s.map σ.toEmbedding = s) :
    orientation σ s = (sign (restricted σ hs) : ℤ) :=
  orientation_sign σ (restricted σ hs) fun _ => rfl

omit [LinearOrder E] in
private theorem parity_sq (s : Finset E) : parity s * parity s = 1 := by
  rw [parity, ← mul_pow]
  simp

/-- Every nonempty invariant transitive set contributes exactly one minus sign. -/
theorem cycle_sign (σ : Equiv.Perm E) {s : Finset E} (hs : s.map σ.toEmbedding = s)
    (hne : s.Nonempty) (htrans : ∀ a ∈ s, ∀ b ∈ s, σ.SameCycle a b) :
    parity s * orientation σ s = -1 := by
  let τ := restricted σ hs
  have hcy : ∀ x y : ↥s, τ.SameCycle x y :=
    fun x y => SameCycle.subtypePerm (htrans x x.property y y.property)
  obtain ⟨a, ha⟩ := hne
  let x : ↥s := ⟨a, ha⟩
  rw [orientation_restricted σ hs]
  change parity s * (sign τ : ℤ) = -1
  by_cases hx : τ x = x
  · have hu : ∀ y : ↥s, x = y := fun y => (hcy x y).eq_of_left hx
    have ht : τ = 1 := by ext y; exact congrArg Subtype.val ((hu _).symm.trans (hu _))
    have hs1 : s = {a} := by
      ext b
      rw [mem_singleton]
      exact ⟨fun hb => congrArg Subtype.val (hu ⟨b, hb⟩).symm, fun h => h ▸ ha⟩
    rw [ht, sign_one, Units.val_one, mul_one]
    simp [hs1, parity]
  · have his : τ.IsCycle := ⟨x, hx, fun {y} _ => hcy x y⟩
    have hsu : τ.support = univ := by
      ext y
      rw [mem_support, iff_true_intro (mem_univ y)]
      exact iff_true_intro fun hy => hx (by rw [← (hcy y x).eq_of_left hy, hy])
    rw [his.sign, hsu, card_univ, Fintype.card_coe, Units.val_neg, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one, mul_neg]
    exact congrArg Neg.neg (parity_sq s)

/-- Count all cycles, including fixed points. -/
def cycleCount {X : Type} [DecidableEq X] [Fintype X] (τ : Equiv.Perm X) : ℕ :=
  Fintype.card X - τ.support.card + τ.cycleType.card

theorem orientation_cycles (σ : Equiv.Perm E) {s : Finset E} (hs : s.map σ.toEmbedding = s) :
    parity s * orientation σ s = (-1 : ℤ) ^ cycleCount (restricted σ hs) := by
  rw [orientation_restricted σ hs, sign_of_cycleType, sum_cycleType,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, parity, ← pow_add, cycleCount,
    Fintype.card_coe]
  let τ := restricted σ hs
  have hle : τ.support.card ≤ s.card := by simpa using card_le_univ τ.support
  have he : s.card + (τ.support.card + τ.cycleType.card) =
      s.card - τ.support.card + τ.cycleType.card + 2 * τ.support.card := by omega
  rw [he, pow_add, pow_mul]
  simp [τ]


private def extend (σ : Equiv.Perm E) {s : Finset E} (hs : s.map σ.toEmbedding = s) :
    Equiv.Perm E := Equiv.Perm.ofSubtype (restricted σ hs)

private theorem extend_apply (σ : Equiv.Perm E) {s : Finset E} (hs : s.map σ.toEmbedding = s)
    (x : E) : extend σ hs x = if x ∈ s then σ x else x := by
  unfold extend
  split
  · rename_i h
    exact ofSubtype_apply_of_mem (restricted σ hs) h
  · rename_i h
    exact ofSubtype_apply_of_not_mem (restricted σ hs) h

variable [Fintype E]

private theorem orientation_extend (σ : Equiv.Perm E) {s : Finset E} (hs : s.map σ.toEmbedding = s) :
    orientation σ s = (sign (extend σ hs) : ℤ) := by
  rw [orientation_restricted σ hs, extend, sign_ofSubtype]
  congr 3
  apply Subsingleton.elim

/-- Disjoint invariant sets contribute independently to the signed sum. -/
theorem union_sign (σ : Equiv.Perm E) {s t : Finset E} (hs : s.map σ.toEmbedding = s)
    (ht : t.map σ.toEmbedding = t) (hd : Disjoint s t) :
    parity (s ∪ t) * orientation σ (s ∪ t) = parity s * orientation σ s *
      (parity t * orientation σ t) := by
  have hu : (s ∪ t).map σ.toEmbedding = s ∪ t := by rw [map_union, hs, ht]
  have he : extend σ hu = extend σ hs * extend σ ht := by
    ext x
    by_cases hx : x ∈ t
    · have hxs : σ x ∉ s := disjoint_right.mp hd ((preserves ht x).mp hx)
      simp [mul_apply, extend_apply, hx, hxs]
    simp [mul_apply, extend_apply, hx]
  have he' : orientation σ (s ∪ t) = orientation σ s * orientation σ t := by
    rw [orientation_extend σ hu, orientation_extend σ hs, orientation_extend σ ht, he, sign_mul]
    rfl
  rw [he', parity, card_union_of_disjoint hd, pow_add, parity, parity]
  ring

end Evasiveness

/-!
# Decomposing the fixed inputs into cycles

The invariant subsets of a disjoint union of cycles are obtained by
independently keeping or deleting each whole cycle.
-/

namespace Evasiveness
open Finset
variable {E : Type} [LinearOrder E] [Fintype E] {σ : Equiv.Perm E}

def stable (σ : Equiv.Perm E) (u : Finset E) : Finset (Finset E) :=
  u.powerset.filter (fun t => t.map σ.toEmbedding = t)

omit [Fintype E] in
@[simp] theorem mem_stable {u t : Finset E} :
    t ∈ stable σ u ↔ t ⊆ u ∧ t.map σ.toEmbedding = t := by simp [stable]

omit [LinearOrder E] in
theorem contains_cycle {s t : Finset E} {a : E}
    (h : ∀ x ∈ s, ∀ y ∈ s, σ.SameCycle x y) (ht : t.map σ.toEmbedding = t)
    (ha : a ∈ s) (hat : a ∈ t) : s ⊆ t := by
  intro b hb
  obtain ⟨i, rfl⟩ := (h a ha b hb).exists_nat_pow_eq
  clear hb
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ht ▸ (mem_map' σ.toEmbedding).mpr ih

theorem stable_split {s t : Finset E} (hs : s.map σ.toEmbedding = s)
    (h : ∀ x ∈ s, ∀ y ∈ s, σ.SameCycle x y) :
    stable σ (s ∪ t) = stable σ t ∪ (stable σ t).image (s ∪ ·) := by
  ext u
  simp only [mem_union, mem_image, mem_stable]
  constructor
  · rintro ⟨hu, hm⟩
    by_cases hst : ∃ a ∈ s, a ∈ u
    · obtain ⟨a, ha, ha'⟩ := hst
      have hsu := contains_cycle h hm ha ha'
      right
      refine ⟨u \ s, ⟨?_, ?_⟩, union_sdiff_of_subset hsu⟩
      · intro x hx
        obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
        exact (mem_union.mp (hu hx)).resolve_left hn
      · ext y
        obtain ⟨x,rfl⟩ := σ.surjective y
        have aux {v : Finset E} (hv : v.map σ.toEmbedding = v) : σ x ∈ v ↔ x ∈ v :=
          (show σ x ∈ v ↔ σ x ∈ v.map σ.toEmbedding by rw [hv]).trans (mem_map' _)
        exact (mem_map' σ.toEmbedding).trans (by rw [mem_sdiff, mem_sdiff, aux hm, aux hs])
    left
    exact ⟨fun x hx => (mem_union.mp (hu hx)).resolve_left (fun hm => hst ⟨x,hm,hx⟩),hm⟩
  · rintro (⟨hu,hm⟩ | ⟨v,⟨hv,hm⟩,rfl⟩)
    · exact ⟨hu.trans subset_union_right,hm⟩
    exact ⟨union_subset_union Subset.rfl hv, by rw [map_union,hs,hm]⟩

/-- Fixed-face sum restricted to a specified set of coordinates. -/
def fixedOn (σ : Equiv.Perm E) (u : Finset E) (f : Finset E → ℤ) : ℤ :=
  ∑ s ∈ stable σ u, parity s * orientation σ s * f s

theorem fixedOn_univ (σ : Equiv.Perm E) (f : Finset E → ℤ) :
    fixedOn σ univ f = fixedSum σ f := by simp [fixedOn, fixedSum, stable, sum_filter]

omit [Fintype E] in
theorem fixedOn_empty (σ : Equiv.Perm E) (f : Finset E → ℤ) :
    fixedOn σ ∅ f = f ∅ := by simp [fixedOn, stable, sum_filter, parity, orientation]

theorem fixedOn_split {s t : Finset E} (hs : s.map σ.toEmbedding = s)
    (hne : s.Nonempty) (h : ∀ x ∈ s, ∀ y ∈ s, σ.SameCycle x y)
    (hd : Disjoint s t)
    (hneg : ∀ u ∈ stable σ t, parity (s ∪ u) * orientation σ (s ∪ u) =
      -(parity u * orientation σ u))
    (f : Finset E → ℤ) :
    fixedOn σ (s ∪ t) f = fixedOn σ t f - fixedOn σ t (fun u => f (s ∪ u)) := by
  have hdis : Disjoint (stable σ t) ((stable σ t).image (s ∪ ·)) := by
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨v, _, rfl⟩ := mem_image.mp hv
    obtain ⟨a,ha⟩ := hne
    exact disjoint_left.mp hd ha ((mem_stable.mp hu).1 (mem_union_left v ha))
  have hinj : Set.InjOn (s ∪ ·) (stable σ t : Set (Finset E)) := by
    intro u hu v hv he
    have cancel (x) (hx : x ∈ stable σ t) : (s ∪ x) \ s = x :=
      union_sdiff_cancel_left (disjoint_of_subset_right (mem_stable.mp hx).1 hd)
    exact (cancel u hu).symm.trans ((congrArg (· \ s) he).trans (cancel v hv))
  unfold fixedOn
  rw [stable_split hs h, sum_union hdis, sum_image hinj, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun u hu => by rw [hneg u hu, neg_mul]

end Evasiveness

/-! # The graph model -/

namespace Evasiveness

open Finset

abbrev GraphEdge (n : ℕ) := {e : Finset (Fin n) // e.card = 2}

variable {n : ℕ}

def degree (G : Finset (GraphEdge n)) (v : Fin n) : ℕ :=
  (G.filter fun e => v ∈ e.val).card

def Regular (G : Finset (GraphEdge n)) (k : ℕ) : Prop :=
  ∀ v, degree G v = k

def DegreeInvariant (f : Finset (GraphEdge n) → Bool) : Prop :=
  ∀ G H, (univ : Finset (Fin n)).val.map (degree G) = univ.val.map (degree H) →
    f G = f H


end Evasiveness

/-! # Signed counts for cyclic distances -/

namespace Evasiveness

/-- Alternating sum over choices of weights of total weight strictly less than `d`.
The empty selection is the only choice on an empty list. -/
def signedSum : List ℕ → ℕ → ℤ
  | [], d => if 0 < d then 1 else 0
  | w :: ws, d => signedSum ws d - signedSum ws (d - w)

private def signedTerm (d : ℕ) (xs : List ℕ) : ℤ :=
  if xs.sum < d then (-1 : ℤ) ^ xs.length else 0

private theorem signedTerm_cons (w d : ℕ) (xs : List ℕ) :
    signedTerm d (w :: xs) = -signedTerm (d - w) xs := by
  simp only [signedTerm, List.sum_cons, List.length_cons, Nat.add_comm w,
    Nat.add_lt_iff_lt_sub_right, Int.pow_succ, Int.mul_neg_one]
  split <;> simp

private theorem signedTerm_include (w d : ℕ) (ys : List (List ℕ)) :
    ((ys.map (List.cons w)).map (signedTerm d)).sum =
      -(ys.map (signedTerm (d - w))).sum := by
  induction ys with
  | nil => simp
  | cons xs ys ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, signedTerm_cons, ih,
      List.map_cons, List.sum_cons, Int.neg_add]

/-- Choices are sublists counted with multiplicity, since different orbits
may have identical weights. -/
theorem signedSum_eq_sublists (ws : List ℕ) (d : ℕ) :
    signedSum ws d =
      (ws.sublists.map fun xs => if xs.sum < d then (-1 : ℤ) ^ xs.length else 0).sum := by
  change signedSum ws d = (ws.sublists.map (signedTerm d)).sum
  induction ws generalizing d with
  | nil => simp [signedSum, signedTerm]
  | cons w ws ih =>
    rw [signedSum, ((List.sublists_cons_perm_append w ws).map (signedTerm d)).sum_eq,
      List.map_append, List.sum_append, signedTerm_include, ih d, ih (d - w), sub_eq_add_neg]

/-- The order in which the orbits are listed has no effect on the signed sum. -/
theorem signedSum_perm {xs ys : List ℕ} (hp : xs.Perm ys) (d : ℕ) :
    signedSum xs d = signedSum ys d := by
  induction hp generalizing d with
  | nil => rfl
  | cons _ _ ih => simp only [signedSum, ih]
  | swap a b xs =>
    simp only [signedSum, Nat.sub_sub, Nat.add_comm a b]
    omega
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

/-- Degrees of the edge orbits of a cyclic shift. -/
def cyclicWeights (n : ℕ) : List ℕ :=
  if n % 2 = 1 then List.replicate (n / 2) 2 else 1 :: List.replicate (n / 2 - 1) 2

/-- Coefficient of `x^j` in `(1-x)^t`. -/
def signedBinom (t j : ℕ) : ℤ := (-1 : ℤ) ^ j * (t.choose j : ℤ)

theorem signedBinom_ne_zero {t j : ℕ} (h : j ≤ t) : signedBinom t j ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by decide : (-1 : ℤ) ≠ 0))
    (Nat.cast_ne_zero.mpr (Nat.choose_pos h).ne')

private theorem signedBinom_step (t j : ℕ) :
    signedBinom (t + 1) (j + 1) = signedBinom t (j + 1) - signedBinom t j := by
  simp only [signedBinom, Nat.choose_succ_succ', Int.natCast_add, Int.pow_succ,
    Int.mul_neg_one, Int.mul_add, Int.neg_mul]
  omega

@[simp] theorem signedSum_zero (ws : List ℕ) : signedSum ws 0 = 0 := by
  induction ws <;> simp [signedSum, *]

private theorem signedSum_insert (xs ys : List ℕ) (w d : ℕ) :
    signedSum (xs ++ w :: ys) d =
      signedSum (xs ++ ys) d - signedSum (xs ++ ys) (d - w) := by
  induction xs generalizing d with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.cons_append, signedSum, ih]
    rw [Nat.sub_sub, Nat.sub_sub, Nat.add_comm a w]
    omega

/-- Repeating weight `w` applies Pascal's recurrence along each residue class.
A prefix whose later coefficients vanish in that progression contributes a
single initial value. -/
private theorem signedSum_progression (xs : List ℕ) (w r t j : ℕ)
    (hr : r ≤ w) (htail : ∀ x, r + w ≤ x → signedSum xs x = 0) :
    signedSum (xs ++ List.replicate t w) (w * j + r) =
      signedBinom t j * signedSum xs r := by
  induction t generalizing j with
  | zero =>
    rw [List.replicate_zero, List.append_nil]
    cases j with
    | zero => simp [signedBinom]
    | succ j =>
      rw [htail _ (by rw [Nat.mul_succ]; omega)]
      simp [signedBinom]
  | succ t ih =>
    rw [List.replicate_succ, signedSum_insert]
    cases j with
    | zero =>
      rw [ih 0, show w * 0 + r - w = 0 by simpa using Nat.sub_eq_zero_of_le hr,
          signedSum_zero]
      simp [signedBinom]
    | succ j =>
      rw [ih (j + 1), show w * (j + 1) + r - w = w * j + r by rw [Nat.mul_succ]; omega,
          ih j, signedBinom_step, sub_mul]

/-- On an odd number of vertices all feasible regular degrees are even.
On an even number of vertices the one matching gives the same formula
at odd cutoffs. -/
theorem signedSum_cyclic {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (hc : n % 2 = 1 ∨ d % 2 = 1) :
    signedSum (cyclicWeights n) d = signedBinom (n / 2 - 1) ((d - 1) / 2) := by
  let j := (d - 1) / 2
  let r := (d - 1) % 2 + 1
  have hr : r ≤ 2 := by omega
  have hpos : 0 < r := by omega
  have heq : d = 2 * j + r := by omega
  by_cases hodd : n % 2 = 1
  · have hw : cyclicWeights n = [2] ++ List.replicate (n / 2 - 1) 2 := by
      simp only [cyclicWeights, if_pos hodd, List.singleton_append]
      rw [← List.replicate_succ, show n / 2 - 1 + 1 = n / 2 by omega]
    have hv : signedSum [2] r = 1 := by
      simp [signedSum, hpos, Nat.sub_eq_zero_of_le hr]
    have ht : ∀ x, r + 2 ≤ x → signedSum [2] x = 0 := by
      intro x hx
      simp [signedSum, show 0 < x by omega, show 0 < x - 2 by omega]
    calc
      _ = signedSum ([2] ++ List.replicate (n / 2 - 1) 2) (2 * j + r) :=
        congrArg₂ signedSum hw heq
      _ = _ := by rw [signedSum_progression _ _ _ _ _ hr ht, hv, mul_one]
  · have h1 : r = 1 := by omega
    have hw : cyclicWeights n = [1] ++ List.replicate (n / 2 - 1) 2 := by
      simp [cyclicWeights, hodd]
    have hv : signedSum [1] r = 1 := by rw [h1]; decide
    have ht : ∀ x, r + 2 ≤ x → signedSum [1] x = 0 := by
      intro x hx
      simp [signedSum, show 0 < x by omega, show 0 < x - 1 by omega]
    calc
      _ = signedSum ([1] ++ List.replicate (n / 2 - 1) 2) (2 * j + r) :=
        congrArg₂ signedSum hw heq
      _ = _ := by rw [signedSum_progression _ _ _ _ _ hr ht, hv, mul_one]


end Evasiveness

/-!
# The fixed-point test as a hypothesis on a list of orbits

Each block is a set of edges and its common vertex degree. The alternating
count uses the number of selected blocks. Its vanishing for shallow trees is
a separate hypothesis, supplied by a fixed-point argument for the action.
-/

namespace Evasiveness

open Finset

abbrev OrbitBlock (n : ℕ) := Finset (GraphEdge n) × ℕ

variable {n : ℕ}

def orbitUnion (L : List (OrbitBlock n)) := L.toFinset.biUnion Prod.fst

structure RegularPartition (L : List (OrbitBlock n)) (ws : List ℕ) : Prop where
  weights : L.map Prod.snd = ws
  cover : orbitUnion L = univ
  disjoint : L.Pairwise (fun a b => Disjoint a.1 b.1)
  regular : ∀ b ∈ L, Regular b.1 b.2

def orbitSum (f : Finset (GraphEdge n) → Bool) (L : List (OrbitBlock n)) : ℤ :=
  (L.sublists.map fun T => if f (orbitUnion T) then 0 else (-1 : ℤ)^T.length).sum

def OrbitTest (f : Finset (GraphEdge n) → Bool) (ws : List ℕ) : Prop :=
  ∃ L : List (OrbitBlock n), RegularPartition L ws ∧
    ∀ t : Tree (GraphEdge n), (∀ S, t.eval S = f S) →
      t.depth < Fintype.card (GraphEdge n) → orbitSum f L = 0

end Evasiveness

/-! # From a regular partition to a signed sum -/

namespace Evasiveness

open Finset

variable {n : ℕ} {f : Finset (GraphEdge n) → Bool}

private theorem regular_union {T : List (OrbitBlock n)}
    (hd : T.Pairwise (fun a b => Disjoint a.1 b.1))
    (hreg : ∀ b ∈ T, Regular b.1 b.2) :
    Regular (orbitUnion T) (T.map Prod.snd).sum := by
  induction T with
  | nil => simp [Regular, degree, orbitUnion]
  | cons a T ih =>
    obtain ⟨hdis, hT⟩ := List.pairwise_cons.mp hd
    have h : Disjoint a.1 (orbitUnion T) :=
      (disjoint_biUnion_right _ _ _).mpr fun i hi => hdis i (List.mem_toFinset.mp hi)
    have hi := ih hT (fun b hb => hreg b (List.mem_cons_of_mem a hb))
    intro v
    rw [show orbitUnion (a :: T) = a.1 ∪ orbitUnion T from by
      rw [orbitUnion, List.toFinset_cons, biUnion_insert]; rfl]
    unfold degree
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]
    exact congrArg₂ (· + ·) (hreg a (List.mem_cons_self ..) v) (hi v)

theorem RegularPartition.subgraph {L T : List (OrbitBlock n)} {ws : List ℕ}
    (h : RegularPartition L ws) (hs : T.Sublist L) :
    Regular (orbitUnion T) (T.map Prod.snd).sum :=
  regular_union (h.disjoint.sublist hs) (fun b hb => h.regular b (hs.subset hb))

theorem sublists_map {α β : Type} (p : α → β) (L : List α) :
    (L.map p).sublists = L.sublists.map (List.map p) := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    simp only [List.map_append, List.map_singleton, List.sublists_concat, ih,
      List.map_map, Function.comp_def]

/-- A regular orbit partition turns a failure of the query lower bound into
a zero of the corresponding alternating sum. -/
theorem OrbitTest.vanish {d : ℕ} {ws : List ℕ} (h : OrbitTest f ws)
    (hpar : n % 2 = 0 ∨ ws = cyclicWeights n)
    (hcut : ∀ G k, Regular G k → (n % 2 = 0 ∨ k % 2 = 0) → (f G = true ↔ d ≤ k))
    (t : Tree (GraphEdge n)) (ht : ∀ S, t.eval S = f S)
    (hl : t.depth < Fintype.card (GraphEdge n)) : signedSum ws d = 0 := by
  obtain ⟨L,hL,hzero⟩ := h
  refine Eq.trans ?_ (hzero t ht hl)
  rw [signedSum_eq_sublists, ← hL.weights, sublists_map, List.map_map, orbitSum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro T hT
  have hs := List.mem_sublists.mp hT
  have hp : n % 2 = 0 ∨ (T.map Prod.snd).sum % 2 = 0 := by
    by_cases he : n % 2 = 0
    · exact Or.inl he
    have hw := hs.map Prod.snd
    rw [hL.weights,hpar.resolve_left he,cyclicWeights,if_pos (show n % 2 = 1 by omega)] at hw
    obtain ⟨i,_,hi⟩ := List.sublist_replicate_iff.mp hw
    right
    rw [hi,List.sum_replicate,smul_eq_mul]
    omega
  simp only [Function.comp_apply, List.length_map, hcut _ _ (hL.subgraph hs) hp]
  split_ifs <;> first | rfl | omega


end Evasiveness

/-!
# The edge orbits of rotation on a labelled polygon

Rotation by one preserves the cyclic distance of an edge. For each possible
distance all the edges form one orbit. An antipodal orbit contributes one
edge per vertex. Every other orbit contributes two.
-/

namespace Evasiveness
open Finset

/-- An order for chain orientations, using the usual equality test on edges. -/
noncomputable def graphEdgeOrder (n : ℕ) : LinearOrder (GraphEdge n) :=
  let eq : DecidableEq (GraphEdge n) := inferInstance
  letI ord := LinearOrder.lift' (Fintype.equivFin (GraphEdge n)) (Fintype.equivFin _).injective
  { ord with
    toDecidableEq := eq
    compare_eq_compareOfLessAndEq := by
      intro a b
      have h : ord.toDecidableEq = eq := Subsingleton.elim _ _
      rw [← h]
      exact ord.compare_eq_compareOfLessAndEq a b }

variable {n : ℕ}

/-- The permutation of the edges induced by a relabelling of the vertices. -/
def graphPerm (p : Equiv.Perm (Fin n)) : Equiv.Perm (GraphEdge n) :=
  Equiv.subtypeEquiv (p := fun s : Finset (Fin n) => s.card = 2)
    (q := fun s : Finset (Fin n) => s.card = 2) p.finsetCongr (by intro s; simp)

@[simp] theorem graphPerm_val (p : Equiv.Perm (Fin n)) (e : GraphEdge n) :
    (graphPerm p e).val = e.val.map p.toEmbedding := rfl

theorem degree_relabel (p : Equiv.Perm (Fin n)) (G : Finset (GraphEdge n))
    (x : Fin n) : degree (G.map (graphPerm p).toEmbedding) (p x) = degree G x := by
  unfold degree
  rw [filter_map, card_map]
  congr 1
  apply filter_congr
  intro e _
  exact mem_map' p.toEmbedding

theorem DegreeInvariant.relabel {f : Finset (GraphEdge n) → Bool} (hf : DegreeInvariant f)
    (p : Equiv.Perm (Fin n)) (G : Finset (GraphEdge n)) :
    f (G.map (graphPerm p).toEmbedding) = f G := by
  apply hf
  conv_lhs =>
    rw [← map_univ_of_surjective (f := p.toEmbedding) p.surjective, map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun x _ => degree_relabel p G x

namespace Rotation
variable [NeZero n]

private theorem neg_val {a : Fin n} (ha : a ≠ 0) : (-a).val = n - a.val := by
  have ha' : a.val ≠ 0 := fun h => ha (Fin.ext h)
  rw [Fin.neg_def]
  exact Nat.mod_eq_of_lt (by omega)

private theorem cast_val {i : ℕ} (hi : i < n / 2) : ((i+1 : ℕ) : Fin n).val = i + 1 := by
  rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]

private theorem step_ne {i : ℕ} (hi : i < n / 2) : ((i+1 : ℕ) : Fin n) ≠ 0 := by
  intro h
  have h' := cast_val hi
  rw [h, Fin.val_zero] at h'
  omega

/-- Distance a is represented by either endpoint followed by a step of a. -/
def distanceClass (a : Fin n) : Finset (GraphEdge n) :=
  univ.filter fun e => ∃ x, e.val = {x, x + a}

omit [NeZero n] in
@[simp] theorem mem_distanceClass {a : Fin n} {e : GraphEdge n} :
    e ∈ distanceClass a ↔ ∃ x, e.val = {x, x + a} := by simp [distanceClass]

private theorem pair_step {x a y b : Fin n} (ha : a ≠ 0)
    (he : ({x, x + a} : Finset _) = {y, y + b}) : a = b ∨ a = -b := by
  have hx : x ∈ ({y, y + b} : Finset _) := by rw [← he]; simp
  have hy : x + a ∈ ({y, y + b} : Finset _) := by rw [← he]; simp
  have hxa : x + a ≠ x := by simpa using ha
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with h | h <;> rcases hy with g | g
  · exact (hxa (g.trans h.symm)).elim
  · exact Or.inl (add_left_cancel (g.trans (congrArg (· + b) h.symm)))
  · right
    apply add_left_cancel (a := x)
    rw [g, h, add_neg_cancel_right]
  · exact (hxa (g.trans h.symm)).elim

private def forward (x a : Fin n) (ha : a ≠ 0) : GraphEdge n :=
  ⟨{x, x + a}, card_pair (by simpa using ha)⟩

private theorem star (x a : Fin n) (ha : a ≠ 0) :
    (distanceClass a).filter (fun e => x ∈ e.val) =
      {forward x a ha, forward (x - a) a ha} := by
  ext e
  simp only [mem_filter, mem_distanceClass, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨y,hy⟩, hx⟩
    rw [hy] at hx
    rcases mem_insert.mp hx with rfl | hx
    · exact Or.inl (Subtype.ext hy)
    · rw [mem_singleton] at hx
      rw [hx, add_sub_cancel_right]
      exact Or.inr (Subtype.ext hy)
  · rintro (rfl | rfl)
    · exact ⟨⟨_, rfl⟩, by simp [forward]⟩
    · exact ⟨⟨_, rfl⟩, by simp [forward]⟩

private theorem same_forward (x a : Fin n) (ha : a ≠ 0) :
    forward x a ha = forward (x - a) a ha ↔ a = -a := by
  rw [Subtype.ext_iff]
  simp only [forward, sub_add_cancel, sub_eq_add_neg x a, neg_add_cancel_right]
  rw [pair_comm x, insert_inj (by simp [ha]), add_right_inj]

def block (n : ℕ) [NeZero n] (i : ℕ) : OrbitBlock n :=
  (distanceClass ((i+1 : ℕ) : Fin n), if 2 * (i+1) = n then 1 else 2)

private theorem block_regular {i : ℕ} (hi : i < n / 2) :
    Regular (block n i).1 (block n i).2 := by
  intro x
  let a : Fin n := ((i+1 : ℕ) : Fin n)
  have ha : a ≠ 0 := step_ne hi
  have he : a = -a ↔ 2 * (i+1) = n := by
    have hv : a.val = i+1 := cast_val hi
    rw [Fin.ext_iff, neg_val ha, hv]
    omega
  change ((distanceClass a).filter (fun e => x ∈ e.val)).card = if 2 * (i+1) = n then 1 else 2
  rw [star x a ha]
  by_cases h : 2 * (i+1) = n
  · rw [if_pos h, (same_forward x a ha).mpr (he.mpr h)]
    simp
  · rw [if_neg h]
    exact card_pair (fun g => h (he.mp ((same_forward x a ha).mp g)))

private theorem block_disjoint {i j : ℕ} (hi : i < n / 2) (hj : j < n / 2) (h : i ≠ j) :
    Disjoint (block n i).1 (block n j).1 := by
  rw [disjoint_left]
  intro e he hf
  obtain ⟨x,hx⟩ := mem_distanceClass.mp he
  obtain ⟨y,hy⟩ := mem_distanceClass.mp hf
  rcases pair_step (step_ne hi) (hx.symm.trans hy) with hxy | hxy
  · have := congrArg Fin.val hxy
    rw [cast_val hi, cast_val hj] at this
    omega
  · have := congrArg Fin.val hxy
    rw [cast_val hi, neg_val (step_ne hj), cast_val hj] at this
    omega

private theorem block_cover (e : GraphEdge n) : ∃ i < n / 2, e ∈ (block n i).1 := by
  obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp e.property
  have use_dir (x y : Fin n) (hne : x ≠ y) (he : e.val = {x,y})
      (h : (y-x).val ≤ n / 2) : ∃ i < n / 2, e ∈ (block n i).1 := by
    have hp : (y-x).val ≠ 0 := fun h => sub_ne_zero.mpr hne.symm (Fin.ext h)
    refine ⟨(y-x).val - 1, by omega, mem_distanceClass.mpr ⟨x, ?_⟩⟩
    rw [show (y-x).val - 1 + 1 = (y-x).val by omega, Fin.cast_val_eq_self, add_sub_cancel, he]
  by_cases h : (y-x).val ≤ n / 2
  · exact use_dir x y hxy he h
  · apply use_dir y x hxy.symm (he.trans (pair_comm _ _))
    rw [← neg_sub y x, neg_val (sub_ne_zero.mpr hxy.symm)]
    omega

def shift (n : ℕ) [NeZero n] : Equiv.Perm (GraphEdge n) := graphPerm (Equiv.addRight 1)

private theorem shift_step {x a : Fin n} {e : GraphEdge n} (he : e.val = {x, x+a}) :
    (shift n e).val = {x+1, x+1+a} := by
  rw [shift, graphPerm_val, he, map_insert, map_singleton]
  change ({x+1,x+a+1} : Finset _) = _
  rw [add_right_comm x a]

private theorem shift_pow {x a : Fin n} {e : GraphEdge n} (he : e.val = {x, x+a})
    (k : ℕ) : ((shift n ^ k) e).val = {x+k, x+k+a} := by
  induction k with
  | zero => simpa using he
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, shift_step ih, Nat.cast_succ, ← add_assoc]

theorem block_cycle {i : ℕ} (hi : i < n / 2) :
    (block n i).1.map (shift n).toEmbedding = (block n i).1 ∧ (block n i).1.Nonempty ∧
      ∀ e ∈ (block n i).1, ∀ f ∈ (block n i).1, (shift n).SameCycle e f := by
  refine ⟨eq_of_subset_of_card_le ?_ (card_map _).ge,
    ⟨forward 0 _ (step_ne hi), mem_distanceClass.mpr ⟨0, rfl⟩⟩, ?_⟩
  · intro f hf
    obtain ⟨e,he,rfl⟩ := mem_map.mp hf
    obtain ⟨x,hx⟩ := mem_distanceClass.mp he
    exact mem_distanceClass.mpr ⟨x+1, shift_step hx⟩
  · intro e he f hf
    obtain ⟨x,hx⟩ := mem_distanceClass.mp he
    obtain ⟨y,hy⟩ := mem_distanceClass.mp hf
    have h : (shift n ^ (y-x).val) e = f := by
      apply Subtype.ext
      rw [shift_pow hx, Fin.cast_val_eq_self, add_sub_cancel, hy]
    exact h ▸ (Equiv.Perm.SameCycle.rfl (f := shift n) (x := e)).pow_right (n := (y-x).val)

def partition (n : ℕ) [NeZero n] : List (OrbitBlock n) :=
  (List.range (n / 2)).reverse.map (block n)

private theorem partition_weights (hn : 2 ≤ n) :
    (partition n).map Prod.snd = cyclicWeights n := by
  have all_two (m : ℕ) (hm : 2 * m < n) :
      ((List.range m).reverse.map (block n)).map Prod.snd = List.replicate m 2 := by
    rw [List.map_map]
    have hw : ((List.range m).reverse.map (Prod.snd ∘ block n)) =
        List.replicate (List.range m).reverse.length 2 := by
      rw [List.map_eq_replicate_iff]
      intro i hi
      have := List.mem_range.mp (List.mem_reverse.mp hi)
      exact if_neg (show ¬ 2*(i+1) = n by omega)
    simpa using hw
  unfold cyclicWeights partition
  split
  · exact all_two _ (by omega)
  · have h : n/2 = (n/2-1).succ := by omega
    conv_lhs => rw [h, List.range_succ, List.reverse_append]
    simp only [List.reverse_singleton, List.singleton_append, List.map_cons,
      all_two (n/2-1) (by omega)]
    exact congrArg (fun k => k :: List.replicate (n/2-1) 2)
      (if_pos (show 2*(n/2-1+1) = n by omega))

theorem partition_regular (hn : 2 ≤ n) :
    RegularPartition (partition n) (cyclicWeights n) := by
  refine ⟨partition_weights hn, ?_, ?_, ?_⟩
  · apply eq_univ_of_forall
    intro e
    obtain ⟨i,hi,he⟩ := block_cover e
    exact mem_biUnion.mpr ⟨block n i, List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨i, List.mem_reverse.mpr (List.mem_range.mpr hi), rfl⟩), he⟩
  · unfold partition
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun hi hj hij =>
      block_disjoint (List.mem_range.mp (List.mem_reverse.mp hi))
        (List.mem_range.mp (List.mem_reverse.mp hj)) hij)
      (List.nodup_reverse.mpr List.nodup_range)
  · intro b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    exact block_regular (List.mem_range.mp (List.mem_reverse.mp hi))

end Rotation

open Rotation in
/-- The rotation action provides the cyclic list of orbit weights, with
all hypotheses for counting its fixed graphs by unions of orbits. -/
theorem cyclic_chart (hn : 2 ≤ n) :
    ∃ (σ : Equiv.Perm (GraphEdge n)) (L : List (OrbitBlock n)),
      RegularPartition L (cyclicWeights n) ∧
      (∀ s ∈ L, s.1.map σ.toEmbedding = s.1 ∧ s.1.Nonempty ∧
        ∀ a ∈ s.1, ∀ b ∈ s.1, σ.SameCycle a b) ∧
      (∀ f, DegreeInvariant f → ∀ G, f (G.map σ.toEmbedding) = f G) := by
  letI : NeZero n := ⟨by omega⟩
  refine ⟨shift n, partition n, partition_regular hn, ?_, fun _ hf => hf.relabel _⟩
  intro b hb
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
  exact block_cycle (List.mem_range.mp (List.mem_reverse.mp hi))

end Evasiveness

/-! # The cyclic orbit test for simple graphs -/

namespace Evasiveness

open Finset

variable {n : ℕ} {f : Finset (GraphEdge n) → Bool}

private theorem orbitUnion_cons (s : OrbitBlock n) (L : List (OrbitBlock n)) :
    orbitUnion (s :: L) = s.1 ∪ orbitUnion L := by
  simp only [orbitUnion, List.toFinset_cons, biUnion_insert]

theorem orbitSum_cons (f : Finset (GraphEdge n) → Bool) (s : OrbitBlock n)
    (L : List (OrbitBlock n)) :
    orbitSum f (s :: L) = orbitSum f L - orbitSum (fun A => f (s.1 ∪ A)) L := by
  unfold orbitSum
  rw [((List.sublists_cons_perm_append s L).map _).sum_eq, List.map_append,
    List.sum_append, sub_eq_add_neg]
  congr 1
  generalize L.sublists = U
  induction U with
  | nil => simp
  | cons T U ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, orbitUnion_cons,
      pow_succ, mul_neg_one, ih, neg_add]
    split <;> simp

section Fixed

attribute [local instance] graphEdgeOrder

/-- Convert the alternating count over sublists to the signed trace on
invariant subsets. This identity holds for any Boolean function. -/
theorem orbitSum_fixedOn (σ : Equiv.Perm (GraphEdge n)) {L : List (OrbitBlock n)}
    (hdis : L.Pairwise (fun a b => Disjoint a.1 b.1))
    (hcyc : ∀ s ∈ L, s.1.map σ.toEmbedding = s.1 ∧ s.1.Nonempty ∧
      ∀ a ∈ s.1, ∀ b ∈ s.1, σ.SameCycle a b)
    (f : Finset (GraphEdge n) → Bool) :
    orbitSum f L = fixedOn σ (orbitUnion L) (fun G => if f G then 0 else 1) := by
  induction L generalizing f with
  | nil =>
    rw [show orbitUnion ([] : List (OrbitBlock n)) = ∅ by simp [orbitUnion], fixedOn_empty]
    simp [orbitSum,orbitUnion]
  | cons s L ih =>
    obtain ⟨hdis,hL⟩ := List.pairwise_cons.mp hdis
    have hd : Disjoint s.1 (orbitUnion L) :=
      (disjoint_biUnion_right _ _ _).mpr fun i hi => hdis i (List.mem_toFinset.mp hi)
    obtain ⟨hs,hne,h⟩ := hcyc s (List.mem_cons_self ..)
    have hi := ih hL (fun b hb => hcyc b (List.mem_cons_of_mem s hb))
    rw [orbitSum_cons, orbitUnion_cons, hi, hi, fixedOn_split hs hne h hd]
    intro u hu
    obtain ⟨hu,hu'⟩ := mem_stable.mp hu
    rw [union_sign σ hs hu' (disjoint_of_subset_right hu hd), cycle_sign σ hs hne h,
      neg_one_mul]

/-- The cyclic orbit test follows from the rotation action and the
signed fixed-point theorem. -/
theorem cyclic_orbit_test (hn : 2 ≤ n)
    (hm : ∀ ⦃A B⦄, A ⊆ B → f A = true → f B = true)
    (hi : DegreeInvariant f) : OrbitTest f (cyclicWeights n) := by
  obtain ⟨σ,L,hL,hcyc,hinv⟩ := cyclic_chart hn
  refine ⟨L,hL,?_⟩
  intro t ht h
  rw [orbitSum_fixedOn σ hL.disjoint hcyc, hL.cover, fixedOn_univ, ← funext ht]
  apply fixedSum_zero σ t h
  · intro a b hab
    rw [ht,ht]
    exact hm hab
  · intro G
    rw [ht,ht]
    exact hinv f hi G

end Fixed

end Evasiveness

/-! # The property and its positive certificates -/

namespace Evasiveness
open Finset

variable {n k r : ℕ}

/-- At least k of the n vertices have degree at least r. -/
def atLeastDegree (k r : ℕ) (G : Finset (GraphEdge n)) : Bool :=
  decide (k ≤ (univ.filter fun x => r ≤ degree G x).card)

theorem atLeastDegree_invariant (n k r : ℕ) :
    DegreeInvariant (atLeastDegree (n := n) k r) := by
  intro G H he
  have h := congrArg (fun s : Multiset ℕ => (s.filter (r ≤ ·)).card) he
  simp only [Multiset.filter_map, Multiset.card_map] at h
  unfold atLeastDegree
  have heq : (univ.filter fun x => r ≤ degree G x).card =
      (univ.filter fun x => r ≤ degree H x).card := h
  rw [heq]

theorem atLeastDegree_mono {G H : Finset (GraphEdge n)} (h : G ⊆ H)
    (hg : atLeastDegree k r G = true) : atLeastDegree k r H = true := by
  rw [atLeastDegree, decide_eq_true_iff] at hg ⊢
  refine hg.trans (card_le_card ?_)
  intro x hx
  obtain ⟨hx, hdeg⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx, hdeg.trans (card_le_card (filter_subset_filter _ h))⟩

/-- On regular inputs the cutoff is r independently of k. -/
theorem atLeastDegree_cutoff (hk : 1 ≤ k) (hkn : k ≤ n)
    (G : Finset (GraphEdge n)) (d : ℕ) (h : Regular G d) :
    atLeastDegree k r G = true ↔ r ≤ d := by
  unfold Regular at h
  simp only [atLeastDegree, decide_eq_true_iff, h]
  by_cases hrd : r ≤ d
  · simp [hrd,hkn]
  · simp [hrd,show k ≠ 0 by omega]

/-- For every accepting graph there is a set of at most k times r present
edges which guarantees acceptance in every completion. -/
theorem atLeastDegree_certificate {G : Finset (GraphEdge n)}
    (hg : atLeastDegree k r G = true) :
    ∃ C ⊆ G, C.card ≤ k * r ∧ ∀ H, C ⊆ H → atLeastDegree k r H = true := by
  rw [atLeastDegree, decide_eq_true_iff] at hg
  obtain ⟨S,hS,hk⟩ := exists_subset_card_eq hg
  have ex : ∀ x : Fin n, ∃ W : Finset (GraphEdge n), W ⊆ G ∧ W.card ≤ r ∧
      (x ∈ S → W.card = r ∧ ∀ e ∈ W, x ∈ e.val) := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨W,hW,hr⟩ := exists_subset_card_eq (mem_filter.mp (hS hx)).2
      exact ⟨W, hW.trans (filter_subset _ _), hr.le,
        fun _ => ⟨hr, fun _ he => (mem_filter.mp (hW he)).2⟩⟩
    · exact ⟨∅,empty_subset _,by simp,fun h => (hx h).elim⟩
  choose W hW using ex
  refine ⟨S.biUnion W, biUnion_subset.mpr fun x _ => (hW x).1, ?_, ?_⟩
  · rw [← hk]
    exact card_biUnion_le_card_mul S W r fun x _ => (hW x).2.1
  · intro H hH
    rw [atLeastDegree, decide_eq_true_iff, ← hk]
    apply card_le_card
    intro x hx
    obtain ⟨hr,hinc⟩ := (hW x).2.2 hx
    refine mem_filter.mpr ⟨mem_univ _, hr.ge.trans (card_le_card ?_)⟩
    intro e he
    exact mem_filter.mpr ⟨hH (subset_biUnion_of_mem W hx he), hinc e he⟩

/-- In particular, five vertices of degree at least four can be certified by
twenty present edges, regardless of the number of vertices. -/
theorem five_four_certificate {G : Finset (GraphEdge n)} (hg : atLeastDegree 5 4 G = true) :
    ∃ C ⊆ G, C.card ≤ 20 ∧ ∀ H, C ⊆ H → atLeastDegree 5 4 H = true :=
  atLeastDegree_certificate hg

theorem graphEdge_card (n : ℕ) : Fintype.card (GraphEdge n) = n.choose 2 := by
  unfold GraphEdge
  rw [Fintype.card_finset_len, Fintype.card_fin]


end Evasiveness

/-!
# Simultaneous rotations of two equal vertex sets

Within each half the orbits are the usual cyclic distance classes.
Between halves there is one perfect matching per possible offset.
-/
namespace Evasiveness
open Finset

namespace TwoCycles

variable {m n : ℕ}

private def side (e : Bool × Fin m ≃ Fin n) (b : Bool) : Fin m ↪ Fin n :=
  ⟨fun i => e (b,i), fun _ _ h => (Prod.mk.inj (e.injective h)).2⟩

private def liftEdge (p : Fin m ↪ Fin n) : GraphEdge m ↪ GraphEdge n where
  toFun s := ⟨s.val.map p, by rw [card_map, s.property]⟩
  inj' := fun _ _ h => Subtype.ext (map_injective p (congrArg Subtype.val h))

private def liftBlock (e : Bool × Fin m ≃ Fin n) (b : Bool) (s : OrbitBlock m) :
    OrbitBlock n := (s.1.map (liftEdge (side e b)), s.2)

variable (e : Bool × Fin m ≃ Fin n)

private theorem side_mem {b c : Bool} {i : Fin m} {s : GraphEdge m} :
    e (c,i) ∈ (liftEdge (side e b) s).val ↔ c = b ∧ i ∈ s.val := by
  change e (c,i) ∈ s.val.map (side e b) ↔ _
  simp [mem_map, side, eq_comm, and_comm]

private theorem lift_degree (b c : Bool) (i : Fin m) (s : OrbitBlock m)
    (h : Regular s.1 s.2) :
    degree (liftBlock e b s).1 (e (c,i)) = if c = b then s.2 else 0 := by
  unfold degree liftBlock
  rw [filter_map, card_map]
  by_cases hc : c = b
  · simp only [Function.comp_def, side_mem, hc, true_and, if_true]
    exact h i
  · simp [Function.comp_def, side_mem, hc]

private theorem lift_disjoint (s t : OrbitBlock m) :
    Disjoint (liftBlock e false s).1 (liftBlock e true t).1 := by
  rw [disjoint_left]
  intro z hz hz'
  obtain ⟨u,_,rfl⟩ := mem_map.mp hz
  obtain ⟨v,_,he⟩ := mem_map.mp hz'
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < u.val.card by rw [u.property]; decide)
  have he' : e (false,i) ∈ (liftEdge (side e false) u).val :=
    (side_mem e).mpr ⟨rfl,hi⟩
  rw [← he, side_mem] at he'
  exact Bool.false_ne_true he'.1

variable [NeZero m]

private def translate : Equiv.Perm (Fin n) :=
  (e.symm.trans (Equiv.prodCongr (Equiv.refl Bool) (Equiv.addRight 1))).trans e

@[simp] private theorem translate_apply (b : Bool) (x : Fin m) :
    translate e (e (b,x)) = e (b,x+1) := by
  simp only [translate, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

private def Cycle {α : Type} (σ : Equiv.Perm α) (s : Finset α) :=
  s.map σ.toEmbedding = s ∧ s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, σ.SameCycle a b

private theorem liftCycle {α β : Type} [Finite α] {σ : Equiv.Perm α} {τ : Equiv.Perm β}
    {s : Finset α} (p : α ↪ β) (hs : Cycle σ s) (hp : ∀ x, p (σ x) = τ (p x)) :
    Cycle τ (s.map p) := by
  obtain ⟨hs,hn,hc⟩ := hs
  refine ⟨?_, map_nonempty.mpr hn, ?_⟩
  · have h : p.trans τ.toEmbedding = σ.toEmbedding.trans p :=
      Function.Embedding.ext fun x => (hp x).symm
    rw [map_map, h, ← map_map, hs]
  · intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
    obtain ⟨k,_,hk⟩ := (hc x hx y hy).exists_pow_eq'
    have hh : (τ ^ k) (p x) = p y := by
      rw [← hk, Equiv.Perm.coe_pow, Equiv.Perm.coe_pow]
      exact ((show Function.Semiconj p σ τ from hp).iterate_right k x).symm
    exact hh ▸ (Equiv.Perm.SameCycle.refl τ (p x)).pow_right (n := k)

private theorem lift_cycle (b : Bool) {s : OrbitBlock m}
    (hs : s ∈ Rotation.partition m) : Cycle (graphPerm (translate e)) (liftBlock e b s).1 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
  refine liftCycle (σ := Rotation.shift m) (side e b |> liftEdge)
    (Rotation.block_cycle (List.mem_range.mp (List.mem_reverse.mp hi))) ?_
  intro t
  apply Subtype.ext
  change (t.val.map (Equiv.addRight 1).toEmbedding).map (side e b) =
    (t.val.map (side e b)).map (translate e).toEmbedding
  rw [map_map, map_map]
  congr 1
  exact Function.Embedding.ext fun x => (translate_apply e b x).symm

private def cross (a : Fin m) : Fin m ↪ GraphEdge n where
  toFun x := ⟨{e (false,x), e (true,x+a)}, card_pair (by simp)⟩
  inj' := by
    intro x y h
    have h' : ({e (false,x),e (true,x+a)} : Finset _) =
        {e (false,y),e (true,y+a)} := congrArg Subtype.val h
    have hx : e (false,x) ∈ ({e (false,y),e (true,y+a)} : Finset _) := by rw [← h']; simp
    simpa using hx

private def crossBlock (a : Fin m) : OrbitBlock n := (univ.map (cross e a), 1)

private theorem cross_cycle (a : Fin m) : Cycle (graphPerm (translate e)) (crossBlock e a).1 := by
  refine liftCycle (σ := Equiv.addRight 1) (cross e a)
    ⟨map_univ_of_surjective (Equiv.addRight 1).surjective, univ_nonempty, ?_⟩ ?_
  · intro x _ y _
    have hp (k : ℕ) : (Equiv.addRight (1 : Fin m) ^ k) x = x+k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, Nat.cast_succ, ← add_assoc]
        rfl
    have h : (Equiv.addRight (1 : Fin m) ^ (y-x).val) x = y := by rw [hp]; simp
    exact h ▸ (Equiv.Perm.SameCycle.refl (Equiv.addRight 1) x).pow_right (n := (y-x).val)
  · intro x
    apply Subtype.ext
    rw [graphPerm_val]
    change ({e (false,x+1),e (true,x+1+a)} : Finset _) =
      ({e (false,x),e (true,x+a)} : Finset _).map (translate e).toEmbedding
    rw [map_insert, map_singleton]
    simp [add_right_comm x a]

private theorem cross_regular (a : Fin m) : Regular (crossBlock e a).1 (crossBlock e a).2 := by
  intro v
  obtain ⟨⟨b,x⟩,rfl⟩ := e.surjective v
  unfold degree crossBlock
  rw [filter_map, card_map]
  cases b
  · simp [cross, filter_eq, Function.comp_def]
  · simp [cross, filter_eq, Function.comp_def, ← sub_eq_iff_eq_add]

private theorem cross_disjoint {a b : Fin m} (h : a ≠ b) :
    Disjoint (crossBlock e a).1 (crossBlock e b).1 := by
  rw [disjoint_left]
  intro s hs hs'
  obtain ⟨x,_,rfl⟩ := mem_map.mp hs
  obtain ⟨y,_,hy⟩ := mem_map.mp hs'
  have hx : e (false,x) ∈ (cross e a x).val := by simp [cross]
  have hx' : e (true,x+a) ∈ (cross e a x).val := by simp [cross]
  rw [← hy] at hx hx'
  have he : x = y := by simpa [cross] using hx
  subst y
  exact h (by simpa [cross] using hx')

private theorem lift_cross_disjoint (b : Bool) (s : OrbitBlock m) (a : Fin m) :
    Disjoint (liftBlock e b s).1 (crossBlock e a).1 := by
  rw [disjoint_left]
  intro z hz hz'
  obtain ⟨x,_,rfl⟩ := mem_map.mp hz'
  obtain ⟨t,_,ht⟩ := mem_map.mp hz
  have hx : e (false,x) ∈ (cross e a x).val := by simp [cross]
  have hx' : e (true,x+a) ∈ (cross e a x).val := by simp [cross]
  rw [← ht,side_mem] at hx hx'
  exact Bool.false_ne_true (hx.1.trans hx'.1.symm)

private def halves (b : Bool) := (Rotation.partition m).map (liftBlock e b)

private noncomputable def between := (univ : Finset (Fin m)).toList.map (crossBlock e)

private theorem within_cover (hm : 2 ≤ m) (b : Bool) {z : GraphEdge n} {x y : Fin m}
    (h : z.val = {e (b,x), e (b,y)}) :
    ∃ s ∈ halves e b, z ∈ s.1 := by
  have hne : x ≠ y := by
    rintro rfl
    have hc := z.property
    rw [h] at hc
    simp at hc
  let u : GraphEdge m := ⟨{x,y},card_pair hne⟩
  have hu : u ∈ orbitUnion (Rotation.partition m) := by
    rw [(Rotation.partition_regular (by omega : 2 ≤ m)).cover]
    exact mem_univ _
  obtain ⟨s,hs,hu⟩ := mem_biUnion.mp hu
  refine ⟨liftBlock e b s,List.mem_map.mpr ⟨s,List.mem_toFinset.mp hs,rfl⟩,
    mem_map.mpr ⟨u,hu,Subtype.ext ?_⟩⟩
  change ({x,y} : Finset _).map (side e b) = z.val
  rw [h, map_insert, map_singleton]
  rfl

private theorem between_cover {z : GraphEdge n} {x y : Fin m}
    (h : z.val = {e (false,x), e (true,y)}) : ∃ s ∈ between e, z ∈ s.1 := by
  refine ⟨crossBlock e (y-x),List.mem_map.mpr ⟨y-x,mem_toList.mpr (mem_univ _),rfl⟩,
    mem_map.mpr ⟨x,mem_univ _,Subtype.ext ?_⟩⟩
  change ({e (false,x),e (true,x+(y-x))} : Finset _) = z.val
  rw [add_sub_cancel,h]

private theorem cover (hm : 2 ≤ m) :
    orbitUnion (halves e false ++ halves e true ++ between e) = univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨u,v,_,h⟩ := card_eq_two.mp z.property
  obtain ⟨⟨b,x⟩,rfl⟩ := e.surjective u
  obtain ⟨⟨c,y⟩,rfl⟩ := e.surjective v
  rw [orbitUnion,mem_biUnion]
  simp only [List.mem_toFinset,List.mem_append]
  cases b <;> cases c
  · obtain ⟨s,hs,hz⟩ := within_cover e hm false h
    exact ⟨s,.inl (.inl hs),hz⟩
  · obtain ⟨s,hs,hz⟩ := between_cover e h
    exact ⟨s,.inr hs,hz⟩
  · obtain ⟨s,hs,hz⟩ := between_cover e (h.trans (pair_comm _ _))
    exact ⟨s,.inr hs,hz⟩
  · obtain ⟨s,hs,hz⟩ := within_cover e hm true h
    exact ⟨s,.inl (.inr hs),hz⟩

private theorem disjoint (hm : 2 ≤ m) :
    (halves e false ++ halves e true ++ between e).Pairwise (fun a b => Disjoint a.1 b.1) := by
  have hw (b : Bool) : (halves e b).Pairwise (fun a b => Disjoint a.1 b.1) :=
    List.pairwise_map.mpr ((Rotation.partition_regular (by omega : 2 ≤ m)).disjoint.imp
      (fun {_ _} h => (disjoint_map (liftEdge (side e b))).mpr h))
  rw [List.pairwise_append, List.pairwise_append]
  refine ⟨⟨hw _, hw _, ?_⟩, ?_, ?_⟩
  · intro s hs t ht
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hs
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ht
    exact lift_disjoint e u v
  · exact List.pairwise_map.mpr (univ.nodup_toList.imp (fun {_ _} h => cross_disjoint e h))
  · intro s hs t ht
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨u,_,rfl⟩ := List.mem_map.mp hs
      exact lift_cross_disjoint e false u a
    · obtain ⟨u,_,rfl⟩ := List.mem_map.mp hs
      exact lift_cross_disjoint e true u a

private theorem cycles :
    ∀ s ∈ halves e false ++ halves e true ++ between e, Cycle (graphPerm (translate e)) s.1 := by
  intro s hs
  simp only [List.mem_append] at hs
  rcases hs with (hs|hs)|hs
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
    exact lift_cycle e false hu
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hs
    exact lift_cycle e true hu
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hs
    exact cross_cycle e a

private theorem half_weights (hm : 2 ≤ m) (b : Bool) :
    (halves e b).map Prod.snd = cyclicWeights m := by
  rw [halves, List.map_map]
  exact (Rotation.partition_regular (by omega)).weights

private theorem between_weights :
    (between e).map Prod.snd = List.replicate m 1 := by
  rw [between, List.map_map]
  have h : (univ : Finset (Fin m)).toList.map (Prod.snd ∘ crossBlock e) =
      List.replicate (univ : Finset (Fin m)).toList.length 1 :=
    List.map_eq_replicate_iff.mpr fun _ _ => rfl
  simpa using h

omit [NeZero m] in
private theorem left_mem (b : Bool) (x : Fin m) :
    e (b,x) ∈ univ.map (side e false) ↔ b = false := by
  simp [mem_map,side,eq_comm]

end TwoCycles

open TwoCycles in
/-- Simultaneous rotation of two cycles gives two internal copies of
the single-cycle chart and a list of m cross matchings. -/
theorem two_cycles_chart {m : ℕ} (hm : 2 ≤ m) :
    ∃ (σ : Equiv.Perm (GraphEdge (2*m))) (L R X : List (OrbitBlock (2*m)))
      (S : Finset (Fin (2*m))),
      S.card = m ∧ L.map Prod.snd = cyclicWeights m ∧ R.map Prod.snd = cyclicWeights m ∧
      X.map Prod.snd = List.replicate m 1 ∧ orbitUnion (L ++ R ++ X) = univ ∧
      (L ++ R ++ X).Pairwise (fun a b => Disjoint a.1 b.1) ∧
      (∀ s ∈ L ++ R ++ X, s.1.map σ.toEmbedding = s.1 ∧ s.1.Nonempty ∧
        ∀ a ∈ s.1, ∀ b ∈ s.1, σ.SameCycle a b) ∧
      (∀ f, DegreeInvariant f → ∀ G, f (G.map σ.toEmbedding) = f G) ∧
      (∀ a ∈ L, ∀ v, degree a.1 v = if v ∈ S then a.2 else 0) ∧
      (∀ a ∈ R, ∀ v, degree a.1 v = if v ∈ S then 0 else a.2) ∧
      (∀ a ∈ X, Regular a.1 a.2) := by
  letI : NeZero m := ⟨by omega⟩
  let e : Bool × Fin m ≃ Fin (2*m) := Fintype.equivOfCardEq (by simp)
  refine ⟨graphPerm (translate e), halves e false, halves e true, between e,
    univ.map (side e false), by simp, half_weights e hm _, half_weights e hm _,
    between_weights e, cover e hm, TwoCycles.disjoint e hm, cycles e,
    fun _ hf => hf.relabel _, ?_, ?_, ?_⟩
  · intro a ha v
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    obtain ⟨⟨b,x⟩,rfl⟩ := e.surjective v
    rw [lift_degree e false b x u ((Rotation.partition_regular (by omega)).regular u hu),
      if_congr (left_mem e b x) rfl rfl]
    rfl
  · intro a ha v
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    obtain ⟨⟨b,x⟩,rfl⟩ := e.surjective v
    rw [lift_degree e true b x u ((Rotation.partition_regular (by omega)).regular u hu),
      if_congr (left_mem e b x) rfl rfl]
    cases b <;> rfl
  · intro a ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    exact cross_regular e j

end Evasiveness

/-! # Grouping cross matchings by their number -/

namespace Evasiveness
open Finset

private theorem choose_sublists (m : ℕ) (g : ℕ → ℤ) :
    (((List.replicate m 1 : List ℕ).sublists).map fun T => g T.sum).sum =
      ∑ t ∈ range (m+1), (m.choose t : ℤ) * g t := by
  induction m generalizing g with
  | zero => simp
  | succ m ih =>
    have hs := sum_choose_succ_mul (fun t _ => g t) m
    simp only at hs
    rw [List.replicate_succ, ((List.sublists_cons_perm_append _ _).map _).sum_eq,
      List.map_append, List.sum_append, List.map_map, hs, ih]
    simp only [Function.comp_def, List.sum_cons, Nat.add_comm 1]
    rw [ih (fun t => g (t+1))]

/-- Group the selected perfect matchings by how many were included. -/
theorem cross_sum (m : ℕ) (f : ℕ → ℤ) :
    ((List.replicate m 1).sublists.map fun T => (-1 : ℤ)^T.length * f T.sum).sum =
      ∑ t ∈ Finset.range (m+1), (-1 : ℤ)^t * (m.choose t : ℤ) * f t := by
  refine Eq.trans ?_ ((choose_sublists m (fun t => (-1 : ℤ)^t * f t)).trans ?_)
  · congr 1
    apply List.map_congr_left
    intro T h
    obtain ⟨i,_,rfl⟩ := List.sublist_replicate_iff.mp (List.mem_sublists.mp h)
    simp [List.sum_replicate]
  · exact sum_congr rfl fun _ _ => by ring

end Evasiveness

namespace Evasiveness
open Finset

/-- Signed sum for two cycles of length m and degree threshold d. -/
def twoCycleSum (m d : ℕ) : ℤ :=
  ∑ t ∈ range (m+1), (-1 : ℤ)^t * (m.choose t : ℤ) * (signedSum (cyclicWeights m) (d-t))^2

/-- In even order the antipodal matching cancels the no inputs at
any even cutoff. -/
theorem signedSum_cyclic_even {m d : ℕ} (hm : m % 2 = 0) (hd : d % 2 = 0) :
    signedSum (cyclicWeights m) d = 0 := by
  have aux (k u : ℕ) (hu : u % 2 = 0) :
      signedSum (List.replicate k 2) u = signedSum (List.replicate k 2) (u-1) := by
    induction k generalizing u with
    | zero => simp only [List.replicate_zero, signedSum]; split_ifs <;> omega
    | succ k ih =>
      rw [List.replicate_succ, signedSum, signedSum, ih u hu, ih (u-2) (by omega),
        show u-2-1 = u-1-2 by omega]
  rw [cyclicWeights, if_neg (by omega), signedSum, aux _ _ hd, sub_self]

end Evasiveness

namespace Evasiveness
open Finset

/-- A single rotation suffices if the order or the degree cutoff is odd. -/
theorem degree_one_cycle {n k d : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hd : 1 ≤ d) (hdn : d < n) (h : n % 2 = 1 ∨ d % 2 = 1) :
    Evasive (atLeastDegree (n := n) k d) := by
  intro t ht
  by_contra hdepth
  have test := cyclic_orbit_test hn
    (fun ⦃_ _⦄ => atLeastDegree_mono) (atLeastDegree_invariant n k d)
  have he := test.vanish (d := d) (Or.inr rfl)
    (fun G r hG _ => atLeastDegree_cutoff hk hkn G r hG) t ht (lt_of_not_ge hdepth)
  rw [signedSum_cyclic hn hd h] at he
  exact signedBinom_ne_zero (by omega) he

namespace AllRanks

section Subtotals

variable {α β : Type}

/-- Alternating sum over all choices from a list. -/
private def subtotal (L : List α) (f : List α → ℤ) : ℤ :=
  (L.sublists.map fun T => (-1 : ℤ)^T.length * f T).sum

private theorem subtotal_congr {L : List α} {f g : List α → ℤ}
    (h : ∀ T, T.Sublist L → f T = g T) : subtotal L f = subtotal L g := by
  unfold subtotal
  congr 1
  exact List.map_congr_left fun T hT => congrArg _ (h T (List.mem_sublists.mp hT))

private theorem subtotal_map (L : List α) (p : α → β) (f : List β → ℤ) :
    subtotal L (fun T => f (T.map p)) = subtotal (L.map p) f := by
  simp only [subtotal,sublists_map,List.map_map,Function.comp_def,List.length_map]

private theorem sum_flatMap (L : List α) (f : α → List ℤ) :
    (L.flatMap f).sum = (L.map fun x => (f x).sum).sum := by
  induction L <;> simp_all

private theorem subtotal_append (L R : List α) (f : List α → ℤ) :
    subtotal (L ++ R) f = subtotal R (fun r => subtotal L (fun l => f (l ++ r))) := by
  unfold subtotal
  rw [List.sublists_append, List.bind_eq_flatMap, List.map_flatMap, sum_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  rw [List.map_map, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro l _
  simp only [Function.comp_def,List.length_append,pow_add]
  ring

private theorem subtotal_zero (L : List α) (hne : L ≠ []) (z : ℤ) :
    subtotal L (fun _ => z) = 0 := by
  cases L with
  | nil => contradiction
  | cons x L =>
    unfold subtotal
    rw [((List.sublists_cons_perm_append x L).map _).sum_eq, List.map_append,
      List.sum_append, List.map_map, ← List.sum_map_add]
    simp [Function.comp_def,pow_succ]

private theorem subtotal_mul_right (L : List α) (f : List α → ℤ) (z : ℤ) :
    subtotal L (fun T => f T * z) = subtotal L f * z := by
  simp only [subtotal, ← List.sum_map_mul_right, mul_assoc]

private theorem subtotal_mul_left (L : List α) (f : List α → ℤ) (z : ℤ) :
    subtotal L (fun T => z * f T) = z * subtotal L f := by
  simp only [subtotal, ← List.sum_map_mul_left, mul_left_comm z]

private theorem subtotal_add (L : List α) (f g : List α → ℤ) :
    subtotal L (fun T => f T + g T) = subtotal L f + subtotal L g := by
  simp only [subtotal,mul_add,List.sum_map_add]

end Subtotals

variable {n m : ℕ}

private def weight (L : List (OrbitBlock n)) := (L.map Prod.snd).sum

private def under (d t : ℕ) (L : List (OrbitBlock n)) : ℤ :=
  if weight L < d - t then 1 else 0

private theorem subtotal_under (d : ℕ) (L : List (OrbitBlock n)) (t : ℕ) :
    subtotal L (under d t) = signedSum (L.map Prod.snd) (d-t) := by
  unfold under weight
  rw [subtotal_map L Prod.snd (fun T => if T.sum < d-t then 1 else 0),
    signedSum_eq_sublists,subtotal]
  simp [mul_ite]

/-- Add the degree contributions of a disjoint family of edge sets. -/
private theorem degree_union {T : List (OrbitBlock n)}
    (hd : T.Pairwise (fun a b => Disjoint a.1 b.1)) (v : Fin n) :
    degree (orbitUnion T) v = (T.map fun b => degree b.1 v).sum := by
  induction T with
  | nil => simp [degree, orbitUnion]
  | cons a T ih =>
    obtain ⟨hdis,hT⟩ := List.pairwise_cons.mp hd
    have h : Disjoint a.1 (orbitUnion T) :=
      (disjoint_biUnion_right _ _ _).mpr fun i hi => hdis i (List.mem_toFinset.mp hi)
    rw [show orbitUnion (a :: T) = a.1 ∪ orbitUnion T from by
      rw [orbitUnion, List.toFinset_cons, biUnion_insert]; rfl]
    rw [List.map_cons,List.sum_cons,← ih hT]
    unfold degree
    rw [filter_union,card_union_of_disjoint (disjoint_filter_filter h)]

private theorem degrees {L R X : List (OrbitBlock n)} {S : Finset (Fin n)}
    (hd : (L ++ R ++ X).Pairwise (fun a b => Disjoint a.1 b.1))
    (hl : ∀ a ∈ L, ∀ v, degree a.1 v = if v ∈ S then a.2 else 0)
    (hr : ∀ a ∈ R, ∀ v, degree a.1 v = if v ∈ S then 0 else a.2)
    (hx : ∀ a ∈ X, Regular a.1 a.2)
    (v : Fin n) : degree (orbitUnion (L ++ R ++ X)) v =
      if v ∈ S then weight L + weight X else weight R + weight X := by
  rw [degree_union hd, List.map_append,List.map_append,List.sum_append,List.sum_append,
    List.map_congr_left (l := L) (fun b hb => hl b hb v),
    List.map_congr_left (l := R) (fun b hb => hr b hb v),
    List.map_congr_left (l := X) (fun b hb => hx b hb v)]
  by_cases hv : v ∈ S <;> simp [weight,hv]

private def coeff (k m : ℕ) : ℤ := if k ≤ m then 1 else -1
private def extra (k m : ℕ) : ℤ := if k ≤ m then 0 else 1

/-- When either side alone can supply k vertices this is an intersection.
For smaller halves it is a union, computed by inclusion-exclusion. -/
private theorem no_indicator (d : ℕ) {k : ℕ} {L R X : List (OrbitBlock (2*m))} {S : Finset (Fin (2*m))}
    (hk : 1 ≤ k) (hkn : k ≤ 2*m) (hs : S.card = m)
    (hdeg : ∀ v, degree (orbitUnion (L ++ R ++ X)) v =
      if v ∈ S then weight L + weight X else weight R + weight X) :
    (if atLeastDegree k d (orbitUnion (L ++ R ++ X)) then (0 : ℤ) else 1) =
      coeff k m * (under d (weight X) L * under d (weight X) R) +
      extra k m * under d (weight X) L + extra k m * under d (weight X) R := by
  have hf : (univ.filter fun v => d ≤ degree (orbitUnion (L ++ R ++ X)) v) =
      if d ≤ weight L + weight X then
        if d ≤ weight R + weight X then univ else S
      else if d ≤ weight R + weight X then Sᶜ else ∅ := by
    ext v
    by_cases hv : v ∈ S <;> by_cases hl : d ≤ weight L + weight X <;>
      by_cases hr : d ≤ weight R + weight X <;> simp [hdeg,hv,hl,hr,-List.append_assoc]
  have hc : Sᶜ.card = m := by rw [card_compl, hs, Fintype.card_fin]; omega
  simp only [atLeastDegree,decide_eq_true_eq,hf]
  unfold under coeff extra
  split_ifs <;> simp only [card_fin,hc,hs,card_empty] at * <;> omega

private theorem nonempty_weights {L : List (OrbitBlock n)} (hm : 2 ≤ m)
    (hw : L.map Prod.snd = cyclicWeights m) : L ≠ [] := by
  rintro rfl
  unfold cyclicWeights at hw
  split at hw
  · have h := congrArg List.length hw
    simp only [List.length_map,List.length_nil,List.length_replicate] at h
    omega
  · contradiction

private theorem internal_sums (d k : ℕ) {L R : List (OrbitBlock n)} (hm : 2 ≤ m)
    (hl : L.map Prod.snd = cyclicWeights m) (hr : R.map Prod.snd = cyclicWeights m) (t : ℕ) :
    subtotal R (fun r => subtotal L (fun l =>
      coeff k m * (under d t l * under d t r) + extra k m * under d t l + extra k m * under d t r)) =
      coeff k m * (signedSum (cyclicWeights m) (d-t))^2 := by
  have inner (r : List (OrbitBlock n)) :
      subtotal L (fun l =>
        coeff k m * (under d t l * under d t r) + extra k m * under d t l + extra k m * under d t r) =
        coeff k m * (subtotal L (under d t) * under d t r) + extra k m * subtotal L (under d t) := by
    rw [subtotal_add, subtotal_zero _ (nonempty_weights hm hl), add_zero,
      subtotal_add, subtotal_mul_left, subtotal_mul_right, subtotal_mul_left]
  simp only [inner]
  rw [subtotal_add, subtotal_zero _ (nonempty_weights hm hr), add_zero,
    subtotal_mul_left, subtotal_mul_left, subtotal_under, subtotal_under, hl, hr, sq]

private theorem orbit_total (d : ℕ) {k : ℕ} {L R X : List (OrbitBlock (2*m))} {S : Finset (Fin (2*m))}
    (hm : 2 ≤ m) (hk : 1 ≤ k) (hkn : k ≤ 2*m) (hs : S.card = m)
    (hL : L.map Prod.snd = cyclicWeights m) (hR : R.map Prod.snd = cyclicWeights m)
    (hX : X.map Prod.snd = List.replicate m 1)
    (hd : (L ++ R ++ X).Pairwise (fun a b => Disjoint a.1 b.1))
    (hl : ∀ a ∈ L, ∀ v, degree a.1 v = if v ∈ S then a.2 else 0)
    (hr : ∀ a ∈ R, ∀ v, degree a.1 v = if v ∈ S then 0 else a.2)
    (hx : ∀ a ∈ X, Regular a.1 a.2) :
    orbitSum (atLeastDegree k d) (L ++ R ++ X) = coeff k m * twoCycleSum m d := by
  let g := fun T : List (OrbitBlock (2*m)) =>
    if atLeastDegree k d (orbitUnion T) then (0 : ℤ) else 1
  have he : orbitSum (atLeastDegree k d) (L ++ R ++ X) = subtotal (L ++ R ++ X) g := by
    simp [orbitSum,subtotal,g,mul_ite]
  rw [he, subtotal_append]
  let p := fun t => (signedSum (cyclicWeights m) (d-t))^2
  refine Eq.trans (b := subtotal X (fun x => coeff k m * p (weight x))) ?_ ?_
  · apply subtotal_congr
    intro x hx'
    rw [subtotal_append]
    refine Eq.trans ?_ (internal_sums d k hm hL hR (weight x))
    apply subtotal_congr
    intro r hr'
    apply subtotal_congr
    intro l hl'
    apply no_indicator d hk hkn hs
    exact degrees (hd.sublist ((hl'.append hr').append hx'))
      (fun a ha => hl a (hl'.subset ha)) (fun a ha => hr a (hr'.subset ha))
      (fun a ha => hx a (hx'.subset ha))
  · rw [subtotal_mul_left]
    unfold weight
    rw [subtotal_map X Prod.snd (fun T => p T.sum),hX,subtotal,cross_sum]
    rfl

end AllRanks

/-- For two equally long cycles, only the sign depends on the rank. -/
theorem degree_two_cycles {m k d : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) (hkn : k ≤ 2*m)
    (hQ : twoCycleSum m d ≠ 0) : Evasive (atLeastDegree (n := 2*m) k d) := by
  letI := graphEdgeOrder (2*m)
  obtain ⟨σ,L,R,X,S,hs,hL,hR,hX,hcov,hd,hcyc,hinv,hl,hr,hx⟩ := two_cycles_chart hm
  have hneq : orbitSum (atLeastDegree k d) (L ++ R ++ X) ≠ 0 := by
    rw [AllRanks.orbit_total d hm hk hkn hs hL hR hX hd hl hr hx]
    exact mul_ne_zero (by unfold AllRanks.coeff; split <;> decide) hQ
  intro t ht
  by_contra! hdepth
  apply hneq
  rw [orbitSum_fixedOn σ hd hcyc, hcov, fixedOn_univ, ← funext ht]
  apply fixedSum_zero σ t hdepth
  · intro A B hAB
    rw [ht, ht]
    exact atLeastDegree_mono hAB
  · intro G
    rw [ht, ht]
    exact hinv _ (atLeastDegree_invariant _ _ _) G

end Evasiveness

namespace Evasiveness
open Finset

/-- On two even cycles and at even cutoff, the internal matchings cancel
all terms with even cross degree. The remaining terms are nonpositive,
and taking 1 or d − m + 1 cross matchings gives a strictly negative term. -/
theorem evenSum_ne {m d : ℕ} (hm : 2 ≤ m) (he : m % 2 = 0) (hd : 1 ≤ d)
    (hdm : d < 2*m) (hde : d % 2 = 0) : twoCycleSum m d ≠ 0 := by
  have hneg {t : ℕ} (ht : t ≤ m) (ho : t % 2 = 1) :
      (-1 : ℤ)^t * (m.choose t : ℤ) < 0 := by
    rw [(Nat.odd_iff.mpr ho).neg_one_pow, neg_one_mul]
    exact neg_neg_of_pos (Nat.cast_pos.mpr (Nat.choose_pos ht))
  unfold twoCycleSum
  apply ne_of_lt
  apply sum_neg'
  · intro t ht
    by_cases ho : t % 2 = 1
    · exact mul_nonpos_of_nonpos_of_nonneg
        (hneg (Nat.le_of_lt_succ (mem_range.mp ht)) ho).le (sq_nonneg _)
    · rw [signedSum_cyclic_even he (show (d-t) % 2 = 0 by omega)]
      simp
  · let t := d - m + 1
    have ht : t ≤ m := by omega
    refine ⟨t, mem_range.mpr (by omega), mul_neg_of_neg_of_pos (hneg ht (by omega)) ?_⟩
    rw [signedSum_cyclic hm (show 1 ≤ d-t by omega) (Or.inr (by omega))]
    exact sq_pos_of_ne_zero (signedBinom_ne_zero (by omega))

end Evasiveness

/-!
# Pairing adjacent binomial differences

For cycles of odd length `2*r+1` and an even threshold `2*s`, the terms for
`2*i` and `2*i+1` cross-matchings share a factor `band r s i`. The difference
of their coefficients is antisymmetric under reflection in the middle of
the row. For `s ≤ r` the larger factor lies on the negative side.
-/

namespace Evasiveness
open Finset

/-- A translated row of squared binomial coefficients, extended by zero. -/
def band (r s i : ℕ) : ℤ :=
  if i < s then ((r-1).choose (s-1-i) : ℤ)^2 else 0

/-- The coefficient after grouping consecutive even and odd terms. -/
def gap (r i : ℕ) : ℤ :=
  ((2*r+1).choose (2*i) : ℤ) - ((2*r+1).choose (2*i+1) : ℤ)

private theorem choose_left_half {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) :
    n.choose a ≤ n.choose b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- Of two positions in a row, the one closer to the middle is at least as large. -/
private theorem choose_nearer {n a b : ℕ} (hab : a ≤ b) (hsum : a + b ≤ n) :
    n.choose a ≤ n.choose b := by
  by_cases hb : b ≤ n / 2
  · exact choose_left_half hab hb
  rw [← Nat.choose_symm (show b ≤ n by omega)]
  exact choose_left_half (by omega) (by omega)

private theorem gap_reflect {r i j : ℕ} (hij : i + j = r) :
    gap r j = -gap r i := by
  unfold gap
  rw [Nat.choose_symm_of_eq_add (show 2*r+1 = 2*j + (2*i+1) by omega),
    Nat.choose_symm_of_eq_add (show 2*r+1 = (2*j+1) + 2*i by omega), neg_sub]

private theorem gap_nonpos {r i : ℕ} (hi : 2*i ≤ r) : gap r i ≤ 0 := by
  rcases hi.eq_or_lt with he | hl
  · have h := gap_reflect (r := r) (i := i) (j := i) (by omega)
    omega
  have h := Nat.choose_le_succ_of_lt_half_left (n := 2*r+1) (r := 2*i) (by omega)
  unfold gap
  omega

private theorem band_compare {r s i j : ℕ} (hs : s ≤ r) (hij : i + j = r) (hle : i ≤ j) :
    band r s j ≤ band r s i := by
  unfold band
  by_cases hj : j < s
  · rw [if_pos hj, if_pos (show i < s by omega), sq, sq]
    apply Int.mul_self_le_mul_self (Int.natCast_nonneg _)
    exact Int.ofNat_le.mpr (choose_nearer (by omega) (by omega))
  rw [if_neg hj]
  split
  · exact Int.pow_nonneg (Int.natCast_nonneg _)
  · exact le_rfl

private theorem pair_nonpos {r s i j : ℕ} (hs : s ≤ r) (hij : i + j = r) (hle : i ≤ j) :
    gap r i * band r s i + gap r j * band r s j ≤ 0 := by
  rw [gap_reflect hij, neg_mul, ← sub_eq_add_neg, ← mul_sub]
  exact mul_nonpos_of_nonpos_of_nonneg (gap_nonpos (by omega))
    (sub_nonneg.mpr (band_compare hs hij hle))

private theorem gap_sum_neg {r s : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r) :
    (∑ i ∈ range (r+1), gap r i * band r s i) < 0 := by
  let f := fun i => gap r i * band r s i
  have h : (∑ i ∈ range (r+1), (f i + f (r-i))) < 0 := by
    apply sum_neg'
    · intro i hi
      have hi' := mem_range.mp hi
      rcases le_total i (r-i) with h | h
      · exact pair_nonpos hsr (by omega) h
      rw [add_comm]
      exact pair_nonpos hsr (by omega) h
    · refine ⟨0, mem_range.mpr (by omega), ?_⟩
      have hg : gap r 0 < 0 := by simp [gap]; omega
      have hb : 0 < band r s 0 := by
        rw [band, if_pos (show 0 < s by omega)]
        exact Int.pow_pos (Int.ofNat_pos.mpr (Nat.choose_pos (by omega)))
      have hz : band r s r = 0 := if_neg (not_lt.mpr hsr)
      simp only [f, Nat.sub_zero, hz, mul_zero, add_zero]
      exact mul_neg_of_neg_of_pos hg hb
  have href : (∑ i ∈ range (r+1), f (r-i)) = ∑ i ∈ range (r+1), f i := by
    simpa using sum_range_reflect f (r+1)
  rw [sum_add_distrib, href] at h
  change (∑ i ∈ range (r+1), f i) < 0
  omega

private theorem band_reflect {r s i : ℕ} (hr : 1 ≤ r) (hi : i ≤ r) :
    band r s (r-i) = band r (2*r+1-s) i := by
  unfold band
  split_ifs
  · rw [Nat.choose_symm_of_eq_add (show r-1 =
      (s-1-(r-i)) + (2*r+1-s-1-i) by omega)]
  · rw [Nat.choose_eq_zero_of_lt (show r-1 < s-1-(r-i) by omega)]
    simp
  · rw [Nat.choose_eq_zero_of_lt (show r-1 < 2*r+1-s-1-i by omega)]
    simp
  · rfl

/-- The sum is negative up to the middle and positive thereafter. -/
theorem gap_sum_ne {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hsr : s ≤ 2*r) :
    (∑ i ∈ range (r+1), gap r i * band r s i) ≠ 0 := by
  by_cases h : s ≤ r
  · exact (gap_sum_neg hs h).ne
  have hneg := gap_sum_neg (r := r) (s := 2*r+1-s) (by omega) (by omega)
  rw [← sum_range_reflect (fun i => gap r i * band r s i), Nat.add_sub_cancel]
  have href : (∑ i ∈ range (r+1), gap r (r-i) * band r s (r-i)) =
      -(∑ i ∈ range (r+1), gap r i * band r (2*r+1-s) i) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl ?_
    intro i hi
    have hi' : i ≤ r := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [gap_reflect (Nat.add_sub_of_le hi'), band_reflect hr hi', neg_mul]
  rw [href]
  exact neg_ne_zero.mpr hneg.ne

end Evasiveness

namespace Evasiveness
open Finset

/-! ### Pairing consecutive cross-matching counts when m is odd -/

private theorem sum_adjacent (f : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ range (2*n), f i = ∑ i ∈ range n, (f (2*i) + f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

/-- Counts 2i and 2i+1 leave the same allowed internal degrees.
Squaring removes the sign of the partial binomial sum. -/
private theorem internal_square {r : ℕ} (hr : 1 ≤ r) (s i b : ℕ) (hb : b ≤ 1) :
    (signedSum (cyclicWeights (2*r+1)) (2*s-(2*i+b)))^2 = band r s i := by
  unfold band
  split
  · rw [signedSum_cyclic (by omega) (by omega) (Or.inl (by omega)),
      show (2*r+1)/2 = r by omega, show (2*s-(2*i+b)-1)/2 = s-1-i by omega]
    unfold signedBinom
    rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    simp
  · rw [show 2*s-(2*i+b) = 0 by omega, signedSum_zero]
    decide

theorem twoCycleSum_odd {r : ℕ} (hr : 1 ≤ r) (s : ℕ) :
    twoCycleSum (2*r+1) (2*s) = ∑ i ∈ range (r+1), gap r i * band r s i := by
  unfold twoCycleSum
  rw [show 2*r+1+1 = 2*(r+1) by omega, sum_adjacent]
  apply sum_congr rfl
  intro i _
  have h0 := internal_square hr s i 0 (by decide)
  simp only [Nat.add_zero] at h0
  rw [h0, internal_square hr s i 1 (by decide), pow_succ, pow_mul]
  unfold gap
  simp [sub_mul, add_mul, sub_eq_add_neg]

end Evasiveness

/-! # All ranks and thresholds -/

namespace Evasiveness
open Finset

/-- When n and d are even, simultaneous rotations of two equal cycles
give a nonzero signed count for every rank. -/
theorem twoCycleSum_ne {m d : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d) (hdm : d < 2*m)
    (hde : d % 2 = 0) : twoCycleSum m d ≠ 0 := by
  by_cases he : m % 2 = 0
  · exact evenSum_ne hm he hd hdm hde
  obtain ⟨r, hr, rfl⟩ : ∃ r, 1 ≤ r ∧ m = 2*r + 1 := ⟨m/2, by omega, by omega⟩
  obtain ⟨s, hs, rfl⟩ : ∃ s, 1 ≤ s ∧ d = 2*s := ⟨d/2, by omega, by omega⟩
  rw [twoCycleSum_odd hr]
  exact gap_sum_ne hr hs (by omega)

/-- Deciding whether the kth largest degree of an n-vertex simple graph
is at least d is evasive for every nonconstant choice of the parameters. -/
theorem degree_threshold_evasive {n k d : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hd : 1 ≤ d) (hdn : d < n) :
    Evasive (atLeastDegree (n := n) k d) := by
  by_cases h : n % 2 = 1 ∨ d % 2 = 1
  · exact degree_one_cycle (by omega) hk hkn hd hdn h
  obtain ⟨m, hm, rfl⟩ : ∃ m, 2 ≤ m ∧ n = 2*m := ⟨n/2, by omega, by omega⟩
  exact degree_two_cycles hm hk hkn (twoCycleSum_ne hm hd hdn (by omega))

/-- Every correct decision tree must inspect every distinct pair on some input. -/
theorem degree_threshold_all_queries {n k d : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hd : 1 ≤ d) (hdn : d < n)
    (t : Tree (GraphEdge n)) (ht : ∀ G, t.eval G = atLeastDegree k d G) :
    ∃ G, (t.asked G).card = n.choose 2 := by
  obtain ⟨G,hG⟩ := (degree_threshold_evasive hk hkn hd hdn).must_query_all t ht
  exact ⟨G, by rw [hG, card_univ, graphEdge_card]⟩

/-- In a union of k disjoint copies of K₁,d and isolated vertices,
any positive certificate contains every edge of every star. -/
theorem degree_threshold_sharp {n k d : ℕ} (hmin : 2 ≤ d) (hn : k * (d+1) ≤ n) :
    ∃ G : Finset (GraphEdge n), atLeastDegree k d G = true ∧
      ∀ C ⊆ G, (∀ H, C ⊆ H → atLeastDegree k d H = true) → k * d ≤ C.card := by
  obtain ⟨p⟩ : Nonempty ((Fin k × Option (Fin d)) ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn)
  let center : Fin k ↪ Fin n :=
    ⟨fun i => p (i,none), fun _ _ h => (Prod.mk.inj (p.injective h)).1⟩
  let edge : Fin k × Fin d ↪ GraphEdge n := {
    toFun := fun x => ⟨{p (x.1,none), p (x.1,some x.2)}, card_pair (by simp)⟩
    inj' := by
      rintro ⟨i,j⟩ ⟨a,b⟩ h
      have hx : p (i,some j) ∈ ({p (a,none), p (a,some b)} : Finset (Fin n)) := by
        rw [← show ({p (i,none), p (i,some j)} : Finset (Fin n)) = {p (a,none), p (a,some b)}
          from congrArg Subtype.val h]
        simp
      simpa using hx }
  let G := univ.map edge
  have hd (i : Fin k) : degree G (center i) = d := by
    unfold degree G
    rw [filter_map,card_map,card_filter,Fintype.sum_prod_type]
    simp [edge, center, Function.comp_def]
  have hsize : (univ.map center).card = k := by simp
  refine ⟨G, ?_, ?_⟩
  · rw [atLeastDegree, decide_eq_true_iff, ← hsize]
    apply card_le_card
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    exact mem_filter.mpr ⟨mem_univ _, (hd i).ge⟩
  intro C hCG hforce
  have hC := hforce C Subset.rfl
  rw [atLeastDegree, decide_eq_true_iff] at hC
  have heq : (univ.filter fun v => d ≤ degree C v) = univ.map center := by
    refine eq_of_subset_of_card_le ?_ (hsize.le.trans hC)
    intro v hv
    by_contra hv'
    have leaf (e) (he : e ∈ C) (hve : v ∈ e.val) :
        ∃ x : Fin k × Fin d, e = edge x ∧ v = p (x.1,some x.2) := by
      obtain ⟨x,_,rfl⟩ := mem_map.mp (hCG he)
      refine ⟨x,rfl,mem_singleton.mp ((mem_insert.mp hve).resolve_left ?_)⟩
      · intro h
        exact hv' (mem_map.mpr ⟨x.1,mem_univ _,h.symm⟩)
    have hle : degree C v ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨⟨i,j⟩,rfl,hij⟩ := leaf a (mem_filter.mp ha).1 (mem_filter.mp ha).2
      obtain ⟨⟨r,s⟩,rfl,hrs⟩ := leaf b (mem_filter.mp hb).1 (mem_filter.mp hb).2
      have h := hij.symm.trans hrs
      simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, Option.some.injEq] at h
      rw [h.1,h.2]
    exact (by omega : ¬ d ≤ 1) ((mem_filter.mp hv).2.trans hle)
  have hall : G ⊆ C := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_map.mp he
    have hv : d ≤ degree C (center x.1) := (mem_filter.mp
      (heq.symm ▸ mem_map_of_mem center (mem_univ x.1) :
        center x.1 ∈ univ.filter fun v => d ≤ degree C v)).2
    have eq : C.filter (fun e => center x.1 ∈ e.val) =
        G.filter (fun e => center x.1 ∈ e.val) :=
      eq_of_subset_of_card_le (filter_subset_filter _ hCG) ((hd x.1).le.trans hv)
    exact (mem_filter.mp (eq.symm ▸ mem_filter.mpr
      ⟨mem_map_of_mem edge hx, mem_insert_self _ _⟩ : edge x ∈
        C.filter (fun e => center x.1 ∈ e.val))).1
  exact le_trans (by simp [G]) (card_le_card hall)

/-! ## The original degree-four examples -/

theorem degree_four_sharp {n k : ℕ} (hn : k * 5 ≤ n) :
    ∃ G : Finset (GraphEdge n), atLeastDegree k 4 G = true ∧
      ∀ C ⊆ G, (∀ H, C ⊆ H → atLeastDegree k 4 H = true) → k * 4 ≤ C.card :=
  degree_threshold_sharp (d := 4) (by decide) hn

theorem degree_four_evasive {n k : ℕ} (hn : 5 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    Evasive (atLeastDegree (n := n) k 4) :=
  degree_threshold_evasive hk hkn (by decide) hn

/-- The five-vertex example for every n ≥ 5. -/
theorem five_four_all {n : ℕ} (hn : 5 ≤ n) :
    Evasive (atLeastDegree (n := n) 5 4) :=
  degree_four_evasive hn (by decide) hn

/-- A worst-case input forces every distinct pair to be queried. -/
theorem five_four_all_queries {n : ℕ} (hn : 5 ≤ n)
    (t : Tree (GraphEdge n)) (ht : ∀ G, t.eval G = atLeastDegree 5 4 G) :
    ∃ G, (t.asked G).card = n.choose 2 := by
  obtain ⟨G,hG⟩ := (five_four_all hn).must_query_all t ht
  exact ⟨G, by rw [hG, card_univ, graphEdge_card]⟩

/-- Exact query depth, a worst-case input, and the positive certificate bound. -/
theorem five_four_bounds (n : ℕ) (hn : 5 ≤ n) :
    (∃ t : Tree (GraphEdge n),
      (∀ G, t.eval G = atLeastDegree 5 4 G) ∧ t.depth = n.choose 2) ∧
    (∀ t : Tree (GraphEdge n), (∀ G, t.eval G = atLeastDegree 5 4 G) →
      n.choose 2 ≤ t.depth ∧ ∃ G, (t.asked G).card = n.choose 2) ∧
    (∀ G : Finset (GraphEdge n), atLeastDegree 5 4 G = true →
      ∃ C ⊆ G, C.card ≤ 20 ∧ ∀ H, C ⊆ H → atLeastDegree 5 4 H = true) := by
  refine ⟨?_, ?_, fun _ h => five_four_certificate h⟩
  · obtain ⟨t, ht, hd⟩ := exists_full_tree (atLeastDegree (n := n) 5 4)
    exact ⟨t, ht, hd.trans (graphEdge_card n)⟩
  · intro t ht
    exact ⟨(graphEdge_card n) ▸ five_four_all hn t ht, five_four_all_queries hn t ht⟩

/-- The ten-vertex case uses the theorem for all sizes. -/
theorem ten_vertices (t : Tree (GraphEdge 10))
    (ht : ∀ G, t.eval G = atLeastDegree 5 4 G) :
    45 ≤ t.depth ∧ ∃ G, (t.asked G).card = 45 := by
  have h := (five_four_bounds 10 (by decide)).2.1 t ht
  rwa [show Nat.choose 10 2 = 45 by decide] at h

/-- Five disjoint copies of K₁,₄, with any remaining vertices isolated,
give a positive instance in which all twenty edges are essential. -/
theorem five_four_sharp {n : ℕ} (hn : 25 ≤ n) :
    ∃ G : Finset (GraphEdge n), atLeastDegree 5 4 G = true ∧
      ∀ C ⊆ G, (∀ H, C ⊆ H → atLeastDegree 5 4 H = true) → 20 ≤ C.card :=
  degree_four_sharp (k := 5) hn

end Evasiveness
