import IU611TagTransfer

/-! The injection obtained from the separating family has an ordinal-set definition. Inverting the actual injection and taking rooted closure gives the two definitions with parameter U_a. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open IU16410
namespace IU611.L
universe u
variable {M : Sets.{u}} {α : Type u} {E : Context M α}
variable [z : ZF M] {a b c d e f g h i j k l m n p q r s t v w x y : M.obj}

variable {u : M.obj}

omit z in
theorem Pure.tc {E : Frame M α} {a t : α → M.obj} (ha : Var E a) (ht : Var E t) :
    Pure E (fun x => TC M (a x) (t x)) := by
  unfold TC Sets.isTrans
  repeat' pureStep

theorem RelativeOD.invert (od : RelativeOD M u u b) (hb : GraphOn M b s)
    (inj : M.InjOn b s) (ha : M.mem a s) : RelativeOD M u (M.app b a) a := by
  obtain ⟨i,oi,e⟩ := ordinalDecoding.mp od
  let v := M.app b a
  let P := fun y => ∃ f, EvalOD M u u i f ∧ M.atPair f y v
  let E := Frame.more M u v i
  have hu : Var E (fun _ => u) := ⟨1,fun _ => rfl⟩
  have hv : Var E (fun _ => v) := ⟨2,fun _ => rfl⟩
  have hi : Var E (fun _ => i) := ⟨3,fun _ => rfl⟩
  have hy : Var E id := ⟨0,fun _ => rfl⟩
  have d : Pure E P := by unfold P;repeat' first | apply Pure.evalOD | pureStep
  apply reflectWithOrdinal oi d
  intro y
  constructor
  · rintro ⟨_,k,l⟩
    obtain rfl := e.functional k
    exact inj _ _ (val hb l).1 ha (val hb l).2.symm
  rintro rfl
  exact ⟨_,e,hb.2 _ ha⟩

theorem RelativeOD.closure (od : RelativeOD M u v a) (ht : TC M a t) :
    RelativeOD M u v t := by
  obtain ⟨i,oi,e⟩ := ordinalDecoding.mp od
  let P := fun y => ∃ x, EvalOD M u v i x ∧ TC M x y
  let E := Frame.more M u v i
  have hu : Var E (fun _ => u) := ⟨1,fun _ => rfl⟩
  have hv : Var E (fun _ => v) := ⟨2,fun _ => rfl⟩
  have hi : Var E (fun _ => i) := ⟨3,fun _ => rfl⟩
  have hy : Var E id := ⟨0,fun _ => rfl⟩
  have d : Pure E P := by unfold P;repeat' first | apply Pure.evalOD | apply Pure.tc | pureStep
  apply reflectWithOrdinal oi d
  intro y
  constructor
  · rintro ⟨_,k,l⟩
    obtain rfl := e.functional k
    exact tcUnique l ht
  rintro rfl
  exact ⟨_,e,ht⟩

theorem rootTag (hu : Ordinals M u) (o : M.Ordinal d)
    (hb : M.Map b s (M.power d)) (inj : M.InjOn b s) (od : RelativeOD M u u b)
    (ha : M.mem a s) (ht : TC M a t) :
    ∃ w, Tag M u (M.app b a) w ∧ Ordinals M w ∧ RelativeOD M w w a ∧
      RelativeOD M w w t ∧ ∀ x, RelativeOD M u (M.app b a) x ↔ RelativeOD M w w x := by
  have hv : Ordinals M (M.app b a) := fun _ h =>
    memberOrd o ((z.power_spec ..).mp (hb.2 _ ha).1 _ h)
  obtain ⟨w,e⟩ := tagExists hu hv
  have oa := (replaceTag hu hv e).mp (od.invert (graph hb) inj ha)
  exact ⟨_,e,e.ord,oa,oa.closure ht,fun _ => replaceTag hu hv e⟩

theorem relationOD (ad : ADPlus M) (hc : Cantor M c) (sq : Square M r c) :
    ∃ u, Ordinals M u ∧ DescribesRelation M u c r ∧ RelativeOD M u u r := by
  obtain ⟨u,ou,h⟩ := describesRelation ad hc sq
  let P := fun y => ∃ c, Cantor M c ∧ DescribesRelation M u c y
  let E := Frame.fixed M u
  have hu : Var E (fun _ => u) := ⟨1,fun _ => rfl⟩
  have hy : Var E id := ⟨0,fun _ => rfl⟩
  have d : Pure E P := by unfold P Cantor;repeat' first | apply Pure.describesRelation | pureStep
  refine ⟨_,ou,h,reflectOD d (fun y => ?_)⟩
  constructor
  · rintro ⟨_,k,l⟩
    obtain rfl := z.ext _ _ (fun i => (hc i).trans (k i).symm)
    exact z.ext _ _ (fun i => (l i).trans (h i).symm)
  rintro rfl
  exact ⟨_,hc,h⟩

end IU611.L
