import TraceRealization
import OrdinaryNames
import InternalTopology

/-! Ground closure follows from first-order separation on the actual
codes. This discharges the closure argument of truth_of_raw. -/

set_option autoImplicit false
set_option warningAsError true
universe u
namespace IU16410

namespace Formula
variable {M : ZFCModel.{u}}
def neg (p : Formula) := p.imp .bot
def conj (p q : Formula) := (p.imp q.neg).neg
def disj (p q : Formula) := p.neg.imp q
def equiv (p q : Formula) := (p.imp q).conj (q.imp p)
def ex (p : Formula) := p.neg.all.neg
def subset (a b : Nat) := all ((mem 0 (a+1)).imp (mem 0 (b+1)))
def pairAt (z x y : Nat) :=
  all ((mem 0 (z+1)).equiv ((eq 0 (x+1)).disj (eq 0 (y+1))))
def orderedAt (z x y : Nat) :=
  ex (ex ((pairAt 1 (x+2) (x+2)).conj
    ((pairAt 0 (x+2) (y+2)).conj (pairAt (z+2) 1 0))))
def entry (a x y : Nat) := ex ((orderedAt 0 (x+1) (y+1)).conj (mem 0 (a+1)))

variable (s : Nat → M.obj)
theorem neg_spec (p) : (neg p).holds M.mem s ↔ ¬holds M.mem s p := Iff.rfl
theorem conj_spec (p q) : (conj p q).holds M.mem s ↔ holds M.mem s p ∧ holds M.mem s q := by
  simp [conj, neg, holds]
theorem disj_spec (p q) : (disj p q).holds M.mem s ↔ holds M.mem s p ∨ holds M.mem s q := by
  simp [disj, neg, holds, imp_iff_or_not, or_comm]
theorem ex_spec (p) : (ex p).holds M.mem s ↔ ∃ x, holds M.mem (push x s) p := by
  simp [ex, neg, holds]
theorem subset_spec (a b) : (subset a b).holds M.mem s ↔ M.sub (s a) (s b) := Iff.rfl
theorem pair_spec (z x y) : (pairAt z x y).holds M.mem s ↔ s z = M.pair (s x) (s y) := by
  have iff_spec (s' : Nat → M.obj) (p q : Formula) :
      (equiv p q).holds M.mem s' ↔ (p.holds M.mem s' ↔ q.holds M.mem s') := by
    rw [equiv, conj_spec (M := M)]
    exact iff_iff_implies_and_implies.symm
  simp only [pairAt, holds, iff_spec, disj_spec (M := M), push]
  exact ⟨fun h => M.laws.ext _ _ fun i => (h i).trans (M.laws.pair_spec _ _ _).symm,
    fun h i => by rw [h]; exact M.laws.pair_spec _ _ _⟩
theorem ordered_spec (z x y) :
    (orderedAt z x y).holds M.mem s ↔ s z = M.ordered (s x) (s y) := by
  simp only [orderedAt, ex_spec (M := M), conj_spec (M := M), pair_spec (M := M), push]
  exact ⟨by rintro ⟨_, _, rfl, rfl, h⟩; exact h, fun h => ⟨_, _, rfl, rfl, h⟩⟩
theorem entry_spec (a x y) : (entry a x y).holds M.mem s ↔ M.atPair (s a) (s x) (s y) := by
  simp only [entry, ex_spec (M := M), conj_spec (M := M), ordered_spec (M := M), holds, push]
  exact ⟨by rintro ⟨_, rfl, h⟩; exact h, fun h => ⟨_, rfl, h⟩⟩
end Formula

namespace TraceRealization
open InvariantsUniversality.CohenSpectrum Formula
variable {E : IU16410.CohenExtension.{u}} (R : TraceRealization E)
variable {X : Type u}

theorem old_of_formula (hx : R.V.old X) (s : Set X) (p : Formula) (v : Nat → E.ground.obj)
    (h : ∀ x, x ∈ s ↔ p.holds E.ground.mem (push (R.elem hx x).val v)) :
    s ∈ R.V.subsets X := by
  obtain ⟨a, ha⟩ := E.ground.laws.separation p v (R.code hx)
  refine (R.old_subsets hx s).mpr ⟨a, fun z hz => ((ha z).mp hz).1, ?_⟩
  intro x
  rw [ha, h]
  exact ⟨fun h' => ⟨(R.elem hx x).property, h'⟩, And.right⟩

theorem old_fiber (hx : R.V.old X) (s : Set (X × P)) (hs : s ∈ R.V.subsets (X × P))
    (x : X) : {p | (x,p) ∈ s} ∈ R.V.subsets P := by
  obtain ⟨a, _, ha⟩ := (R.old_subsets (R.V.prod hx R.oldP) s).mp hs
  apply R.old_of_formula R.oldP _ (entry 1 2 0) (push a fun _ => (R.elem hx x).val)
  intro p
  rw [Set.mem_ofPred, ha, R.pair_code, entry_spec (M := E.ground)]
  exact Iff.rfl

theorem old_complement (hx : R.V.old X) (s : Set X) (hs : s ∈ R.V.subsets X) :
    sᶜ ∈ R.V.subsets X := by
  obtain ⟨a, _, ha⟩ := (R.old_subsets hx s).mp hs
  apply R.old_of_formula hx _ (neg (mem 0 1)) (fun _ => a)
  intro x
  rw [Set.mem_compl_iff, ha]
  exact Iff.rfl

theorem old_union (s : Set P) (hs : s ∈ R.V.subsets P) (t : Set P) (ht : t ∈ R.V.subsets P) :
    s ∪ t ∈ R.V.subsets P := by
  obtain ⟨a, _, ha⟩ := (R.old_subsets R.oldP s).mp hs
  obtain ⟨b, _, hb⟩ := (R.old_subsets R.oldP t).mp ht
  apply R.old_of_formula R.oldP _ (disj (mem 0 1) (mem 0 2)) (push a fun _ => b)
  intro p
  rw [Set.mem_union, ha, hb, disj_spec (M := E.ground)]
  exact Iff.rfl

def test (d : Bool) (p q : P.{u}) := if d then p ≤ q else q ≤ p
def ordTest (d : Bool) (i j : Nat) := if d then subset j i else subset i j

theorem order_read (d : Bool) (v : Nat → E.ground.obj) (p q : P)
    (h : v 0 = (R.elem R.oldP q).val) (h' : v 1 = (R.elem R.oldP p).val) :
    (ordTest d 1 0).holds E.ground.mem v ↔ test d p q := by
  cases d <;> simp only [ordTest, test, Bool.false_eq_true, ↓reduceIte,
    subset_spec (M := E.ground), h, h', R.order]

theorem old_order (d : Bool) (s : Set P) (hs : s ∈ R.V.subsets P) :
    {p : P | ∃ q, test d p q ∧ q ∈ s} ∈ R.V.subsets P := by
  obtain ⟨a, _, ha⟩ := (R.old_subsets R.oldP s).mp hs
  apply R.old_of_formula R.oldP _ (ex ((mem 0 2).conj ((ordTest d 1 0).conj (mem 0 3))))
    (push (R.code R.oldP) fun _ => a)
  intro p
  simp only [Set.mem_ofPred, ex_spec (M := E.ground), conj_spec (M := E.ground), holds, push]
  constructor
  · rintro ⟨q, h, hq⟩
    exact ⟨_, (R.elem R.oldP q).property, (R.order_read d _ p q rfl rfl).mpr h, (ha q).mp hq⟩
  · rintro ⟨y, hy, h, e⟩
    obtain ⟨q, rfl⟩ := R.exists_decode R.oldP hy
    exact ⟨q, (R.order_read d _ p q rfl rfl).mp h, (ha q).mpr e⟩

theorem old_rows (d : Bool) (hx : R.V.old X) (s : Set (X × P)) (hs : s ∈ R.V.subsets (X × P)) :
    {z : X × P | ∃ q, test d z.2 q ∧ (z.1, q) ∈ s} ∈ R.V.subsets (X × P) := by
  obtain ⟨a, _, ha⟩ := (R.old_subsets (R.V.prod hx R.oldP) s).mp hs
  apply R.old_of_formula (R.V.prod hx R.oldP) _
    (ex (ex (ex ((orderedAt 3 2 1).conj
      ((mem 0 4).conj ((ordTest d 1 0).conj (entry 5 2 0)))))))
    (push (R.code R.oldP) fun _ => a)
  rintro ⟨x, p⟩
  simp only [Set.mem_ofPred, ex_spec (M := E.ground), conj_spec (M := E.ground),
    ordered_spec (M := E.ground), entry_spec (M := E.ground), holds, push]
  rw [R.pair_code hx x p]
  have row (q : P) : (x, q) ∈ s ↔
      E.ground.atPair a (R.elem hx x).val (R.elem R.oldP q).val := by
    rw [ha, R.pair_code]
    exact Iff.rfl
  constructor
  · rintro ⟨q, h, hq⟩
    exact ⟨_, _, _, rfl, (R.elem R.oldP q).property, (R.order_read d _ p q rfl rfl).mpr h,
      (row q).mp hq⟩
  · rintro ⟨a', b', c', eq, hc, h, hq⟩
    obtain ⟨rfl, rfl⟩ := ordered_inj (M := E.ground) eq
    obtain ⟨q, rfl⟩ := R.exists_decode R.oldP hc
    exact ⟨q, (R.order_read d _ p q rfl rfl).mp h, (row q).mpr hq⟩

theorem closure : TraceClosure R.V P where
  oldP := R.oldP
  fiber := R.old_fiber
  complement := R.old_complement
  union := R.old_union
  down := R.old_order true
  up := R.old_order false
  rowsDown := R.old_rows true
  rowsUp := R.old_rows false

end TraceRealization
end IU16410

#print axioms IU16410.TraceRealization.closure
