import D8111Tree

/-! Well-founded Boolean recursion inside the membership structure.
The lower and upper approximations are defined impredicatively over
internal sets. Their simultaneous recursion is monotone in the order
(inclusion, reverse inclusion). The internal induction collapses them. -/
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

variable (B : Basis C)

def gate (z : M.obj) (l w : N M) (P Q : N M → Prop) :=
  (lo l = 0 ∧ ∃ i, P (child w i)) ∨ (lo l = 1 ∧ ¬ Q (child w 0)) ∨
    (lo l ≠ 0 ∧ lo l ≠ 1 ∧ CylTest B z (hi l))

def readN (X : M.obj) (w : N M) := M.mem w.v X
def bound (r : Real M) (z X Y : M.obj) :=
  (∀ w, gate B z (tag r w) w (readN X) (readN Y) → readN X w) ∧
  (∀ w, readN Y w → gate B z (tag r w) w (readN Y) (readN X))
def low (r : Real M) (z : M.obj) (w : N M) :=
  ∀ X Y, bound B r z X Y → readN X w
def high (r : Real M) (z : M.obj) (w : N M) :=
  ∃ X Y, bound B r z X Y ∧ readN Y w

theorem gateD (u : V A a) (l : Num A j) (_w : Num A i)
    {P Q : Γ → N M → Prop}
    (p : D A.up (fun v => P v.1 (child (i v.1) (asN M v.2))))
    (q : D A (fun v => Q v (child (i v) 0))) :
    D A (fun v => gate B (a v) (j v) (i v) (P v) (Q v)) := by
  apply D.or
  · apply D.and (l.lo.eq (Num.const _))
    apply D.exN; exact p
  exact ((l.lo.eq (Num.const 1)).and q.neg).or
    ((l.lo.eq (Num.const 0)).neg.and ((l.lo.eq (Num.const 1)).neg.and (cylTestD B u l.hi)))

theorem boundD {c : Γ → M.obj} (r : RV A x) (u : V A a) (p : V A b) (q : V A c) :
    D A (fun v => bound B (x v) (a v) (b v) (c v)) := by
  let w := Num.norm (V.last A)
  let n := Num.norm (V.last A.up)
  apply D.and <;> apply D.allN
  · apply D.imp _ (w.v.mem p.up)
    apply gateD B u.up (tagD r.up w) w
    · exact (childD w.up n).v.mem p.up.up
    exact (childD w (Num.const 0)).v.mem q.up
  apply D.imp (w.v.mem q.up)
  apply gateD B u.up (tagD r.up w) w
  · exact (childD w.up n).v.mem q.up.up
  exact (childD w (Num.const 0)).v.mem p.up

theorem lowD (r : RV A x) (u : V A a) (w : Num A i) :
    D A (fun v => low B (x v) (a v) (i v)) := by
  apply D.all; apply D.all
  exact (boundD B r.up.up u.up.up (V.last A).up (V.last A.up)).imp
    (w.up.up.v.mem (V.last A).up)
theorem highD (r : RV A x) (u : V A a) (w : Num A i) :
    D A (fun v => high B (x v) (a v) (i v)) := by
  apply D.ex; apply D.ex
  exact (boundD B r.up.up u.up.up (V.last A).up (V.last A.up)).and
    (w.up.up.v.mem (V.last A.up))

theorem gate_mono {P Q R T : N M → Prop} {z : M.obj} {l w : N M}
    (p : ∀ i, active l i → P (child w i) → R (child w i))
    (q : ∀ i, active l i → T (child w i) → Q (child w i)) :
    gate B z l w P Q → gate B z l w R T := by
  rintro (⟨e,i,h⟩|⟨e,h⟩|h)
  · exact .inl ⟨e,i,p i (.inl e) h⟩
  · exact .inr (.inl ⟨e,fun a => h (q 0 (.inr ⟨e,rfl⟩) a)⟩)
  exact .inr (.inr h)

variable (r : Real M) (z : M.obj)
theorem low_step (w : N M) :
    gate B z (tag r w) w (low B r z) (high B r z) → low B r z w := by
  intro h X Y d
  exact d.1 w (gate_mono B (fun _ _ g => g X Y d)
    (fun _ _ g => ⟨X,Y,d,g⟩) h)
theorem high_step (w : N M) :
    high B r z w → gate B z (tag r w) w (high B r z) (low B r z) := by
  rintro ⟨X,Y,d,h⟩
  exact gate_mono B (fun _ _ g => ⟨X,Y,d,g⟩)
    (fun _ _ g => g X Y d) (d.2 w h)

theorem fixpair (w : N M) :
    (low B r z w ↔ gate B z (tag r w) w (low B r z) (high B r z)) ∧
    (high B r z w ↔ gate B z (tag r w) w (high B r z) (low B r z)) := by
  let n := Num.norm (V.root M)
  let m := Num.norm (V.last (base M))
  let L := fun i => gate B z (tag r i) i (low B r z) (high B r z)
  let U := fun i => gate B z (tag r i) i (high B r z) (low B r z)
  have d : Internal L := by
    unfold Internal L
    apply gateD B (V.const z) (tagD (RV.const r) n) n
    · exact lowD B (RV.const r) (V.const z) (childD n.up m)
    exact highD B (RV.const r) (V.const z) (childD n (Num.const 0))
  have e : Internal U := by
    unfold Internal U
    apply gateD B (V.const z) (tagD (RV.const r) n) n
    · exact highD B (RV.const r) (V.const z) (childD n.up m)
    exact lowD B (RV.const r) (V.const z) (childD n (Num.const 0))
  obtain ⟨X,f⟩ := internal_set d
  obtain ⟨Y,g⟩ := internal_set e
  have xl (j) (a : readN X j) : low B r z j := low_step _ _ _ j ((f j).mp a)
  have uy (j) (a : high B r z j) : readN Y j := (g j).mpr (high_step _ _ _ j a)
  have h : bound B r z X Y :=
    ⟨fun j t => (f j).mpr (gate_mono B (fun _ _ => xl _) (fun _ _ => uy _) t),
     fun j t => gate_mono B (fun _ _ => uy _) (fun _ _ => xl _) ((g j).mp t)⟩
  exact ⟨⟨fun v => (f _).mp (v X Y h),low_step _ _ _ _⟩,
    ⟨high_step _ _ _ _,fun v => ⟨X,Y,h,(g _).mpr v⟩⟩⟩

theorem coincide (h : Well r) (w : N M) : low B r z w ↔ high B r z w := by
  apply h.induct (P:=fun w => low B r z w ↔ high B r z w) _ _ w
  · let n := Num.norm (V.root M)
    exact (lowD B (RV.const r) (V.const z) n).iff (highD B (RV.const r) (V.const z) n)
  intro j ih
  rw [(fixpair B r z j).1,(fixpair B r z j).2]
  exact ⟨gate_mono B (fun i t => (ih i t).mp) (fun i t => (ih i t).mp),
    gate_mono B (fun i t => (ih i t).mpr) (fun i t => (ih i t).mpr)⟩

theorem recurse (h : Well r) (w : N M) :
    low B r z w ↔ gate B z (tag r w) w (low B r z) (low B r z) := by
  rw [(fixpair B r z w).1,show high B r z = low B r z from
    funext fun j => propext (coincide B r z h j).symm]

end IU8111DC
