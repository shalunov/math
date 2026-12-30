import FirstJump.Coding.Internal.Drift
import RR.ModelBallEnergy
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Coding.Internal
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4200
variable {s f : Fn M} {x y r t R : Real M} {n m d i j l k : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}
open IU8114 RR.Internal RR.Internal.Rounding
variable {a b c e p q u z w B : N M} {g h : Fn M}
variable {P Q : N M → Prop} {G : Γ → Fn M}
variable {H : N M → Real M → N M → Fn M}
variable {Z : N M → Real M} {Z' : Γ → N M → Real M}

def nextTape (s : Fn M) (d : N M) (x r t : Real M) (i : N M) :=
  vd s (S d) x (join r (extTape t (pos s d) (width s d) i))

theorem nextSeq (a : Inside s) (d : N M) (x r t : Real M) : SeqD (nextTape s d x r t) :=
  fun i => vdD (FnV.fixed a) (Num.const _) (RV.const _)
    ((RV.const _).join (extD (RV.const _) (Num.const _) (Num.const _) i))

/-- The two components of the signed sum. Divide their difference
by 2^(width + q) for a conditional dyadic mean at grid point i. -/
def positive (H : N M → Real M → N M → Fn M) (d n q : N M) (x r t : Real M) :=
  rows H (nextTape (plan H) d x r t) n q (pow (width (plan H) d))

def negative (H : N M → Real M → N M → Fn M) (d n q : N M) (x r t : Real M) :=
  rows H (fun _ => vd (plan H) d x (join r t)) n q (pow (width (plan H) d))

theorem signed (a : GridDef H) (d n q i : N M) (x r t : Real M) :
    positive H d n q x r t i =
      accum (fun h => H n (vd (plan H) (S d) x (join r
        (extTape t (pos (plan H) d) (width (plan H) d) h))) q i) (pow (width (plan H) d)) ∧
    negative H d n q x r t i =
      accum (fun h => H n (vd (plan H) d x (join r
        (extTape t (pos (plan H) d) (width (plan H) d) h))) q i) (pow (width (plan H) d)) := by
  refine ⟨rfl,?_⟩
  have u := clock a
  let Z := fun h => vd (plan H) d x (join r
    (extTape t (pos (plan H) d) (width (plan H) d) h))
  have z : SeqD Z := fun i => vdD (FnV.fixed u.inside) (Num.const _) (RV.const _)
    ((RV.const _).join (extD (RV.const _) (Num.const _) (Num.const _) i))
  apply sum_eq (const_in _) (byIndex a z _ _ _)
  intro h _
  exact congrArg (fun y => H n y q i) (settled u x r (ext_pre t _ _ h)).1

theorem positive_eq (a : GridDef H) (d n q : N M) (x r t : Real M) :
    positive H d n q x r t =
      rows H (children (vd (plan H) d x (join r t)) d (bit (stream x (join r t)) d)
        (markers H d)) n q (pow (width (plan H) d)) := by
  funext i
  have u := clock a
  apply sum_eq (byIndex a (nextSeq u.inside d x r t) n q i)
    (byIndex a (kids _ _ _ _) n q i)
  intro h hh
  exact congrArg (fun y => H n y q i) (sampled_vertex u x r t d _ (table_plan H d) hh)

theorem conditioned (a : GridDef H) (d n q : N M) (x r t : Real M) :
    normOne q (positive H d n q x r t) (negative H d n q x r t) =
      variation H (vd (plan H) d x (join r t)) d (bit (stream x (join r t)) d)
        n (width (plan H) d) (markers H d) q := by
  rw [positive_eq a]
  rfl

theorem depends_past (a : GridDef H) (d n q : N M) (x r : Real M) {t' : Real M}
    (h : Agree t t' (pos (plan H) d)) :
    positive H d n q x r t = positive H d n q x r t' ∧
    negative H d n q x r t = negative H d n q x r t' := by
  have e := settled (clock a) x r h
  rw [positive_eq a,positive_eq a,e.1,e.2,negative,negative,e.1]
  exact ⟨rfl,rfl⟩

def stateIndex (H : N M → Real M → N M → Fn M) (d : N M) (x R : Real M) :=
  slot (ev (pos (plan H) d)) (stateWord (plan H) d x R)

theorem index_spec (a : GridDef H) (d : N M) (x R : Real M) :
    stateIndex H d x R < pow (spanBits d (pastRows H d)) ∧
    parentAt d (pastRows H d) (stateIndex H d x R) = vd (plan H) d x R ∧
    bitAt d (pastRows H d) (stateIndex H d x R) = bit (stream x R) d := by
  have u : Level (ev (pos (plan H) d)) (stateWord (plan H) d x R) := ⟨_,rfl⟩
  have v : spanBits d (pastRows H d) = ev (pos (plan H) d) := by
    rw [plan,pos_eq]
    rfl
  have c := (state_rep (clock a) d x R).2
  unfold parentAt bitAt atom stateIndex
  rw [v,(slot_spec u).2]
  refine ⟨(slot_spec u).1,?_,c.2⟩
  unfold stateParent
  rw [pastRows,stage_history (clockStep (instructionD a))]
  exact c.1

theorem actual_state (a : GridDef H) (d n q : N M) (x r t : Real M) :
    normOne q (positive H d n q x r t) (negative H d n q x r t) =
      stateCost H d (pastRows H d) n q (stateIndex H d x (join r t)) := by
  have h := (index_spec a d x (join r t)).2
  rw [conditioned a,stateCost,h.1,h.2,width_plan]
  rfl

theorem conditioned_le (a : GridDef H) (d n q : N M) (x r t : Real M) :
    normOne q (positive H d n q x r t) (negative H d n q x r t) ≤ drift H d n q := by
  rw [actual_state a]
  exact one_term (cost_in a _ _ _ _) (index_spec a d x (join r t)).1

theorem signed_bound (a : Majorant H) (d n : N M) :
    Later fun q => ∀ x r t, stretch (normOne q (positive H d n q x r t)
      (negative H d n q x r t)) d ≤ stretch (mass q) (width (plan H) d) :=
  (drift_bound a d n).map fun q h x r t =>
    ll (stretch_mono d (conditioned_le a.internal d n q x r t)) h

end FirstJump.Coding.Internal
