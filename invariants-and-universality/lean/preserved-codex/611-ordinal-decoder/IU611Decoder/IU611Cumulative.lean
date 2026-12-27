import IU611OrdinalData

/-! The cumulative hierarchy internal to the same membership structure.
Full power sets here, distinct from relative constructible levels. -/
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

def VLaw (M : Sets.{u}) (i f t : M.obj) :=
  ∀ x, M.mem x t ↔ ∃ j a, M.mem j i ∧ M.atPair f j a ∧ M.sub x a

theorem vLawExists (hf : GraphOn M f i) : ∃ t, VLaw M i f t ∧ ∀ v, VLaw M i f v → v = t := by
  let R := fun j b => ∃ a, M.atPair f j a ∧ b = M.power a
  have ht (j) (hj : M.mem j i) : ∃ b, R j b ∧ ∀ v, R j v → v = b := by
    refine ⟨_,⟨_,hf.2 _ hj,rfl⟩,?_⟩
    rintro _ ⟨_,e,rfl⟩
    exact congrArg M.power (val hf e).2
  obtain ⟨b,hb⟩ := replace i (R:=R) (by unfold R;fo) ht
  suffices h : VLaw M i f (M.sUnion b) from
    ⟨_,h,fun _ e => z.ext _ _ (fun x => (e x).trans (h x).symm)⟩
  intro x
  rw [z.union_spec]
  constructor
  · rintro ⟨a,ha,hx⟩
    obtain ⟨_,k,_,e,rfl⟩ := (hb _).mp ha
    exact ⟨_,_,k,e,(z.power_spec ..).mp hx⟩
  rintro ⟨_,_,k,e,hx⟩
  exact ⟨_,(hb _).mpr ⟨_,k,_,e,rfl⟩,(z.power_spec ..).mpr hx⟩

def cum (M : Sets.{u}) [ZF M] : Rule M where
  law := VLaw M
  describe := by intros;unfold VLaw;fo
  yield := fun _ _ _ e => vLawExists e

def VStage (M : Sets.{u}) [ZF M] (i t : M.obj) := M.Ordinal i ∧ (cum M).Value i t

theorem D.vStage {i t : α → M.obj} (hi : E.V i) (ht : E.V t) :
    D E (fun x => VStage M (i x) (t x)) :=
  (D.ord hi).and ((cum M).valueD hi ht)

theorem vExists (hi : M.Ordinal i) : ∃ t, VStage M i t := by
  obtain ⟨t,h⟩ := (cum M).total hi
  exact ⟨_,hi,h⟩

theorem VStage.unique (h : VStage M i t) (g : VStage M i w) : t = w :=
  (cum M).unique h.1 h.2 g.2

theorem VStage.mem (h : VStage M i t) (x) :
    M.mem x t ↔ ∃ j a, M.mem j i ∧ VStage M j a ∧ M.sub x a := by
  obtain ⟨o,_,k,p⟩ := h
  change VLaw M _ _ _ at p
  rw [p]
  constructor
  · rintro ⟨j,v,hj,hv,q⟩
    rw [(val k.1 hv).2] at q
    exact ⟨_,_,hj,⟨memberOrd o hj,(cum M).past o k hj⟩,q⟩
  rintro ⟨j,v,hj,hv,q⟩
  rw [(cum M).unique hv.1 hv.2 ((cum M).past o k hj)] at q
  exact ⟨_,_,hj,k.1.2 _ hj,q⟩

theorem VStage.mono (h : VStage M i t) (k : VStage M j v) (s : M.sub i j) : M.sub t v := by
  intro x hx
  obtain ⟨_,_,l,g,q⟩ := (h.mem x).mp hx
  exact (k.mem _).mpr ⟨_,_,s _ l,g,q⟩

theorem VStage.trans (h : VStage M i t) : M.isTrans t := by
  intro x hx y hy
  obtain ⟨_,_,l,g,q⟩ := (h.mem x).mp hx
  exact g.mono h (h.1.1 _ l) _ (q _ hy)

theorem VStage.succ (h : VStage M i t) (g : VStage M (M.succ i) v) : v = M.power t := by
  apply z.ext
  intro y
  rw [z.power_spec,g.mem]
  constructor
  · rintro ⟨_,_,l,k,q⟩
    rcases succMem.mp l with l|rfl
    · exact subsetTrans q (k.mono h (h.1.1 _ l))
    rw [k.unique h] at q
    exact q
  exact fun q => ⟨_,_,succMem.mpr (.inr rfl),h,q⟩

theorem vCoversStep (all : ∀ y, M.mem y x → ∃ i t, VStage M i t ∧ M.mem y t) :
    ∃ i t, VStage M i t ∧ M.mem x t := by
  let R := fun y i => ∃ t, VStage M i t ∧ M.mem y t
  have d : DefRel M R := by apply D.binary;unfold R;repeat' first | apply D.vStage | foStep
  obtain ⟨i,oi,k⟩ := collect x d (by
    intro y hy
    obtain ⟨_,_,h,e⟩ := all _ hy
    exact ⟨_,h.1,_,h,e⟩)
  obtain ⟨_,h⟩ := vExists oi
  obtain ⟨_,g⟩ := vExists (succOrdinal oi)
  refine ⟨_,_,g,(g.mem _).mpr ⟨_,_,succMem.mpr (.inr rfl),h,?_⟩⟩
  intro y hy
  obtain ⟨_,s,_,_,l,e⟩ := k _ hy
  exact l.mono h s _ e

end IU611.L
