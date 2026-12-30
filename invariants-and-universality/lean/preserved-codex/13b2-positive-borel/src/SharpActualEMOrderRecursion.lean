import SharpActualEMOrderBase
import SharpActualEMOrderState
import SharpRelativeParameterized
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 17000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A Y Z Z' U R W X S : V.obj}

/-- The diagonal stores the entire level. The strict edges store its
order. At the union stages both components are thus recovered by union. -/
def sharpEMOrderNext (V : ZFCModel.{0}) (A Y Z : V.obj) : Prop :=
  ∃ U R W S, sharpEMOrderState V Y U R ∧ sharpEMStartOrder V A U R W S ∧ sharpEMOrderState V Z W S

def sharpEMOrderStep (V : ZFCModel.{0}) (A Y Z : V.obj) : Prop :=
  sharpEMOrderNext V A Y Z ∨ ((¬ ∃ T, sharpEMOrderNext V A Y T) ∧ Z = Y)

theorem sharp_actual_em_order_next_def
    (d : ∀ a u r w t, V.D (fun s => sharpEMSuccessor V (s a) (s u) (s r) (s w) (s t)))
    (a y z : Nat) : V.D (fun s => sharpEMOrderNext V (s a) (s y) (s z)) := by
  unfold sharpEMOrderNext
  repeat first
    | apply sharp_actual_em_order_state_def
    | apply sharp_actual_em_start_order_def d
    | apply D.some
    | apply D.both

theorem sharp_actual_em_order_step_def
    (d : ∀ a u r w t, V.D (fun s => sharpEMSuccessor V (s a) (s u) (s r) (s w) (s t)))
    (a y z : Nat) : V.D (fun s => sharpEMOrderStep V (s a) (s y) (s z)) := by
  unfold sharpEMOrderStep
  repeat first
    | apply sharp_actual_em_order_next_def d
    | apply D.some
    | apply D.neg
    | apply D.either
    | apply D.both
    | apply D.equal

theorem sharp_actual_em_order_step_unique
    (h : sharpEMOrderStep V A Y Z) (k : sharpEMOrderStep V A Y Z') : Z = Z' := by
  rcases h with h|⟨no,eq⟩ <;> rcases k with k|⟨no',eq'⟩
  · obtain ⟨U,R,W,S,yr,step,zr⟩ := h
    obtain ⟨U',R',W',S',yr',step',zr'⟩ := k
    obtain ⟨rfl,rfl⟩ := sharp_actual_em_order_state_unique yr yr'
    obtain ⟨rfl,rfl⟩ := sharp_actual_em_start_order_unique step step'
    exact sharp_actual_em_order_pack_unique zr zr'
  · exact (no' ⟨_,h⟩).elim
  · exact (no ⟨_,k⟩).elim
  · exact eq.trans eq'.symm

theorem sharp_actual_em_order_recursion (A : V.obj)
    (d : ∀ a u r w t, V.D (fun s => sharpEMSuccessor V (s a) (s u) (s r) (s w) (s t)))
    {a : V.obj} (oa : V.Ordinal a) :
    ∃ J, relativeHistory V (sharpEMOrderStep V A) a J := by
  refine relative_history_with_parameter A (sharp_actual_em_order_step_def d)
    (fun _ _ _ => sharp_actual_em_order_step_unique) ?_ oa
  intro Y
  by_cases e : ∃ Z, sharpEMOrderNext V A Y Z
  · obtain ⟨Z,h⟩ := e
    exact ⟨Z,.inl h⟩
  · exact ⟨Y,.inr ⟨e,rfl⟩⟩

/-- On genuine data the fallback branch cannot fire. -/
theorem sharp_actual_em_order_step_read
    (h : sharpEMOrderState V Y U R) (tr : V.isTrans U) (wo : SharpActualSetWellorder V U R)
    (d : sharpMarkedDefBase V A U W) (step : sharpEMOrderStep V A Y Z) (r : sharpEMOrderRead V Z X S) :
    sharpEMOrderState V Z W S ∧
    (U = V.empty → ∀ x y, ¬ V.atPair S x y) ∧
    (U ≠ V.empty → sharpEMSuccessor V A U R W S) := by
  obtain ⟨B,b,rel,irr⟩ := sharp_actual_em_start_order_exists tr wo d
  obtain ⟨Z',z⟩ := sharp_actual_em_order_pack rel irr
  have correct : sharpEMOrderStep V A Y Z' := .inl ⟨_,_,_,_,h,b,z⟩
  have eq := sharp_actual_em_order_step_unique step correct
  subst Z'
  obtain ⟨rfl,rfl⟩ := sharp_actual_em_order_read_unique r (sharp_actual_em_order_state_read z)
  refine ⟨z,?_⟩
  rcases b with ⟨none,_,empty⟩|⟨⟨x,xu⟩,b⟩
  · have e : U = V.empty := V.laws.ext _ _ fun x => iff_of_false (none _) (V.laws.empty_spec x)
    exact ⟨fun _ _ _ => empty _,fun ne => (ne e).elim⟩
  · exact ⟨fun e => (V.laws.empty_spec _ (e ▸ xu)).elim,fun _ => b⟩
end IU13B2.Dyadic.InternalTree.Loom
