import D8111Extraction

/-! The truth witness at a node records zero or the successor of
the least successful alternative. This removes existential ambiguity
while making a positive union certificate locally verifiable. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}

open IU823FO.Machine (Smallest)
def Stamp (P : N M → Prop) (a : N M) :=
  (a = 0 → ∀ i, ¬P i) ∧ (a ≠ 0 → Smallest P (pred a))
def stamp (P : N M → Prop) := if ∃ i, P i then S (minim P) else 0
theorem stampD {P : Γ → N M → Prop} (d : Family A P) : Num A (fun v => stamp (P v)) :=
  Num.cond (D.exN (r:=P) d) (minD d).s (Num.const 0)
theorem stamp_spec {P : N M → Prop} (d : LocalPred M P) : Stamp P (stamp P) := by
  unfold stamp
  split
  next e => exact ⟨fun h => (sn _ h).elim,fun _ => by rw [pred_s]; exact min_spec d e⟩
  next e => exact ⟨fun _ i h => e ⟨i,h⟩,fun h => (h rfl).elim⟩
theorem Stamp.pos {P : N M → Prop} {a : N M} (d : Stamp P a) :
    a ≠ 0 ↔ ∃ i, P i :=
  ⟨fun p => ⟨_,(d.2 p).1⟩,fun ⟨i,t⟩ e => d.1 e i t⟩
theorem Stamp.unique {P : N M → Prop} {a b : N M} (d : Stamp P a) (e : Stamp P b) :
    a = b := by
  rcases casesN a with rfl|⟨i,rfl⟩
  · exact (not_not.mp fun h => (d.pos.mpr (e.pos.mp h)) rfl).symm
  rcases casesN b with rfl|⟨j,rfl⟩
  · exact ((e.pos.mpr (d.pos.mp (sn _))) rfl).elim
  have v := (d.2 (sn _)).eq (e.2 (sn _))
  rw [pred_s,pred_s] at v
  rw [v]

variable (B : Basis C)
def reason (z : M.obj) (l w : N M) (P : N M → Prop) (i : N M) :=
  (lo l = 0 ∧ P (child w i)) ∨ (lo l = 1 ∧ ¬P (child w 0)) ∨
    (lo l ≠ 0 ∧ lo l ≠ 1 ∧ CylTest B z (hi l))

theorem reasonD (u : V A a) (l : Num A j) (_w : Num A i) (_k : Num A k)
    {P : Γ → N M → Prop}
    (p : D A (fun v => P v (child (i v) (k v))))
    (q : D A (fun v => P v (child (i v) 0))) :
    D A (fun v => reason B (a v) (j v) (i v) (P v) (k v)) :=
  ((l.lo.eq (Num.const 0)).and p).or (((l.lo.eq (Num.const 1)).and q.neg).or
    ((l.lo.eq (Num.const 0)).neg.and ((l.lo.eq (Num.const 1)).neg.and (cylTestD B u l.hi))))

theorem reason_gate (z : M.obj) (l w : N M) (P : N M → Prop) :
    (∃ i, reason B z l w P i) ↔ gate B z l w P P := by
  constructor
  · rintro ⟨i,⟨d,h⟩|h⟩
    · exact .inl ⟨d,i,h⟩
    exact .inr h
  rintro (⟨d,i,h⟩|h)
  · exact ⟨i,.inl ⟨d,h⟩⟩
  exact ⟨0,.inr h⟩

def pos (f : Fn M) (w : N M) := f w ≠ 0
def Certified (r : Real M) (z : M.obj) (f : Fn M) :=
  ∀ w, Stamp (reason B z (tag r w) w (pos f)) (f w)
def witness (r : Real M) (z : M.obj) (w : N M) :=
  stamp (reason B z (tag r w) w (low B r z))

theorem witnessD (r : RV A x) (u : V A a) : FnV A (fun v => witness B (x v) (a v)) := by
  let n := (Num.norm (V.last A)).up
  let m := Num.norm (V.last A.up)
  apply stampD
  unfold Family
  apply reasonD B u.up.up (tagD r.up.up n) n m
  · exact lowD B r.up.up u.up.up (childD n m)
  exact lowD B r.up.up u.up.up (childD n (Num.const _))

variable {r : Real M} {z : M.obj} {f : Fn M}
theorem witness_in (r : Real M) (z : M.obj) : Inside (witness B r z) :=
  (witnessD B (A:=base M) (RV.const r) (V.const z)).internal M.empty

theorem witness_stamp (r : Real M) (z : M.obj) (w : N M) :
    Stamp (reason B z (tag r w) w (low B r z)) (witness B r z w) := by
  apply stamp_spec
  intro Γ A i n
  apply reasonD B (V.const z) (Num.const (tag r w)) (Num.const w) n
  · exact lowD B (RV.const r) (V.const z) (childD (Num.const _) n)
  exact lowD B (RV.const r) (V.const z) (Num.const _)

theorem witness_pos (h : Well r) (z : M.obj) : pos (witness B r z) = low B r z :=
  funext fun w => propext ((witness_stamp B r z w).pos.trans
    ((reason_gate B _ _ _ _).trans (recurse B r z h w).symm))
theorem certified (h : Well r) (z : M.obj) : Certified B r z (witness B r z) := by
  intro w
  rw [witness_pos B h]
  exact witness_stamp B r z w

theorem cert_unique (h : Well r) (u : Inside f) (g : Certified B r z f) :
    f = witness B r z := by
  have s : pos f = low B r z := by
    funext w
    apply propext
    apply h.induct (P:=fun j => pos f j ↔ low B r z j) _ _ w
    · let n := Num.norm (V.root M)
      exact (((FnV.fixed u).call n).eq (Num.const 0)).neg.iff
        (lowD B (RV.const r) (V.const z) n)
    intro v ih
    refine ((g v).pos.trans (reason_gate B _ _ _ _)).trans ?_
    rw [recurse B r z h v]
    exact ⟨gate_mono B (fun j p => (ih j p).mp) (fun j p => (ih j p).mpr),
      gate_mono B (fun j p => (ih j p).mpr) (fun j p => (ih j p).mp)⟩
  funext w
  have t := g w
  rw [s] at t
  exact t.unique (witness_stamp B r z w)

end IU8111DC
