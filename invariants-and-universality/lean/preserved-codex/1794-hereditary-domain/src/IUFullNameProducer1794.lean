import HereditaryDomain1794

/-! The two printed Cohen specializations and the exact Boolean partition
clause at their public Boolean scope, with the ordinary full-name and face-space
consequences on those presentations. No ordinary minimum is asserted here. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}

open IU1631 IU1632
open scoped Ordinal

variable {κ θ : Cardinal.{u+1}} {I : Type (u+1)} [Nontrivial I] {X : I → Type (u+1)}

structure FaceDomain (U O K : Obj.{u}) (X : I → Type (u+1)) (s : Spaces.{u}) : Prop
    extends FullSpaces U O K (keys I) (keys (sites X)) (keys (TaggedFace X)) s where
  equivalent : ∀ J ∈ U, s.Arrays X K U J ↔ s.Families X K U J
  omitted_iff : ∀ J ∈ U, (¬s.Families X K U J) ↔
    ∀ W ∈ U, SetFunction J s.rules W → ∃ A ∈ s.outputs, ¬s.Row X K J W A

theorem Producer.face_spaces (p : Producer V C R g e k) {O K : Obj.{u}}
    (ho : O ∈ V) (hk : K ∈ V) (hi : keys I ∈ V)
    (hx : keys (sites X) ∈ V) (ht : keys (TaggedFace X) ∈ V) :
    ∃ s, FaceDomain (byNames V C g) O K X s := by
  obtain ⟨s,h⟩ := p.context.spaces p.collection ho hk hi hx ht
  exact ⟨s,h,fun _ hj => p.context.same_length h hj,fun _ hj => p.context.omission h hj⟩

def PresentedAxes (e : Presentation P B) (κ θ : Cardinal.{u+1}) :=
  Original e ∧ ∀ n : ℕ, 2 ≤ n →
    ∃ (I : Type (u+1)) (_ : Fintype I) (_ : Nontrivial I) (X : I → Type (u+1)),
      Fintype.card I = n ∧ Full.OnAxes B κ θ X ∧
      ∀ V g : Obj.{u}, Ground V → Collection V → keys P ∈ V → orderGraph P ∈ V →
        SetGeneric V (keys P) (orderGraph P) g →
        ordPreset (ℵ₀ : Cardinal.{u+1}).ord ∈ V → ordPreset κ.ord ∈ V → keys I ∈ V →
        keys (sites X) ∈ V → keys (TaggedFace X) ∈ V →
          ∃ s, FaceDomain (byNames V (keys P) g)
            (ordPreset (ℵ₀ : Cardinal.{u+1}).ord) (ordPreset κ.ord) X s

theorem axes (o : Original e) (h : Full.AllNames B κ θ) : PresentedAxes e κ θ := by
  refine ⟨o,fun n hn => ?_⟩
  obtain ⟨J,f,t,Y,eq,hY⟩ := h.2.2 _ hn
  exact ⟨J,f,t,Y,eq,hY,fun _ _ d c hc hr hg ho hk hi hx ht =>
    (o _ _ d c hc hr hg).1.face_spaces ho hk hi hx ht⟩

theorem add_axes (h : Full.CohenNames κ θ) : PresentedAxes (regular (Add κ)) κ θ :=
  axes (original denseRegular (cohen_reflects κ)) h.2.2.2

theorem presented_face_domains_17_9_4 :
    ((∀ a : Cardinal.{u+1}, ℵ₀ ≤ a → 2 ^ a = Order.succ a) →
      let k := (ℵ_ ω₁ : Cardinal.{u+1})
      Full.CohenNames k (ℵ_ ω) ∧ PresentedAxes (regular (Add k)) k (ℵ_ ω)) ∧
    (∀ κ : Cardinal.{u+1}, κ.IsSingular → κ.IsStrongLimit → ℵ₀ < κ.ord.cof →
      let t := theta κ.ord.cof
      (∀ (B : Type (u+1)) [CompleteBooleanAlgebra B], #(Index B (Color κ)) = κ →
        BooleanExtension B κ t ∧ Full.AllNames B κ t ∧ PresentedAxes (positive B) κ t) ∧
      Full.CohenNames κ t ∧ PresentedAxes (regular (Add κ)) κ t) := by
  obtain ⟨jump,all⟩ := Full.face_domain_17_9_4.{u+1}
  refine ⟨fun h => ⟨jump h,add_axes (jump h)⟩,fun κ hk hs hc => ?_⟩
  obtain ⟨bo,co⟩ := all κ hk hs hc
  refine ⟨fun B _ hp => ?_,co,add_axes co⟩
  obtain ⟨ext,h⟩ := bo B hp
  exact ⟨ext,h,axes (original densePositive positive_reflects) h⟩

end IU1794.Extension.Internal.Ordinary.Total
end
