import IUPrinted15127InternalClassDefinitions
import Mathlib.Algebra.Group.TransferInstance

/-! Sharp upper bound by actual bounded internal presentations.
A presentation names a carrier subset and the multiplication graph
inside the fixed κ-sized set. No arbitrary outside group is installed
as a host. -/

open scoped Cardinal

namespace InvariantsUniversality.OneHornD8

universe u
noncomputable section

variable {G : Type u} {H : Type*} [Group G] [Group H]

private theorem lift_comp_group_hom (e : G→*H) {n : ℕ} (v : Fin n→G)
    (w : FreeGroup (Fin n)) :
    e (FreeGroup.lift v w)=FreeGroup.lift (e ∘ v) w :=
  FreeGroup.lift_unique (f:=e ∘ v) (e.comp (FreeGroup.lift v))
    (fun i=>by simp only [MonoidHom.comp_apply,FreeGroup.lift_apply_of,Function.comp_apply])

theorem originalD8Identities_transport (e : G ≃* H) (h : SatisfiesActualD8GroupIdentities G) :
    SatisfiesActualD8GroupIdentities H := by
  intro n w hD v
  let a := e.symm ∘ v
  have ha : e ∘ a = v := funext fun i=>e.apply_symm_apply (v i)
  have he := lift_comp_group_hom e.toMonoidHom a w
  change e (FreeGroup.lift a w)=FreeGroup.lift (e ∘ a) w at he
  rw [ha] at he
  exact he.symm.trans ((congrArg e (h n w hD a)).trans (map_one e))

theorem originalOneHorn_transport (e : G ≃* H) (h : SatisfiesActualElevenMaskHorn G) :
    SatisfiesActualElevenMaskHorn H := by
  intro F hF
  let R : OriginalMaskFrame G :=
    ⟨e.symm F.a,e.symm F.b,fun i=>e.symm (F.x i),fun i=>e.symm (F.y i)⟩
  have commRead (x y : H) :
      e.symm (commutator x y)=commutator (e.symm x) (e.symm y) := by simp [commutator]
  have eRead (x : Mask) : e.symm (F.e x)=R.e x := commRead _ _
  have mRead (x y : Mask) : e.symm (F.m x y)=R.m x y := commRead _ _
  obtain ⟨hg,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hF
  have hR : R.Antecedent := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro i
      change commutator (e.symm (F.x i)) (e.symm F.a)=1 ∧
        commutator (e.symm (F.y i)) (e.symm F.b)=1 ∧
        commutator (e.symm (F.x i)) (e.symm F.b)=commutator (e.symm F.a) (e.symm (F.y i))
      exact ⟨by simpa only [commRead,map_one] using congrArg e.symm (hg i).1,
        by simpa only [commRead,map_one] using congrArg e.symm (hg i).2.1,
        by simpa only [OriginalMaskFrame.e,commRead] using congrArg e.symm (hg i).2.2⟩
    · simpa only [mRead,eRead] using congrArg e.symm h₁
    · simpa only [mRead,eRead] using congrArg e.symm h₂
    · simpa only [mRead] using congrArg e.symm h₃
    · simpa only [mRead] using congrArg e.symm h₄
    · simpa only [mRead] using congrArg e.symm h₅
    · simpa only [mRead,eRead] using congrArg e.symm h₆
    · simpa only [mRead,eRead] using congrArg e.symm h₇
  exact e.symm.injective ((eRead .D).trans ((h R hR).trans (eRead .Dprime).symm))

abbrev ActualD8PresentationCode (κ : Cardinal.{u}) :=
  Set κ.out × Set (κ.out×κ.out×κ.out)

def actualD8MultiplicationGraph {κ : Cardinal.{u}} (S : Set κ.out) (g : Group S) :
    Set (κ.out×κ.out×κ.out) :=
  let _ : Group S := g
  {p | ∃ x y : S,p=(x.val,y.val,(x*y).val)}

structure ActualD8PresentationWitness {κ : Cardinal.{u}} (c : ActualD8PresentationCode κ) where
  group : Group c.1
  identities : @SatisfiesActualD8GroupIdentities c.1 group
  horn : @SatisfiesActualElevenMaskHorn c.1 group
  graph : actualD8MultiplicationGraph c.1 group=c.2

abbrev ActualD8RealizableCodes (κ : Cardinal.{u}) :=
  {c : ActualD8PresentationCode κ // Nonempty (ActualD8PresentationWitness c)}

def actualD8ChosenPresentation {κ : Cardinal.{u}} (c : ActualD8RealizableCodes κ) :
    ActualD8PresentationWitness c.val :=
  Classical.choice c.property

def actualD8PresentationHost {κ : Cardinal.{u}} (c : ActualD8RealizableCodes κ) :
    ActualD8HornCarrier.{u} where
  Carrier := c.val.1
  instGroup := (actualD8ChosenPresentation c).group
  originalIdentities := (actualD8ChosenPresentation c).identities
  originalHorn := (actualD8ChosenPresentation c).horn

theorem actualD8PresentationCodes_card (κ : Cardinal.{u}) (hκ : Cardinal.aleph0≤κ) :
    #(ActualD8PresentationCode κ)=2^κ := by
  calc
    #(ActualD8PresentationCode κ) = (2^κ)*(2^κ) := by
      simp only [ActualD8PresentationCode,Cardinal.mk_prod,Cardinal.lift_id,Cardinal.mk_set,
        Cardinal.mk_out,Cardinal.mul_eq_self hκ]
    _ = 2^κ := Cardinal.mul_eq_self (hκ.trans (Cardinal.cantor κ).le)

theorem actualD8PresentationHost_covers (κ : Cardinal.{u}) :
    ActualD8HornCoverFamily κ (actualD8PresentationHost (κ:=κ)) := by
  constructor
  · intro c
    exact (Cardinal.mk_set_le c.val.1).trans_eq (Cardinal.mk_out κ)
  · intro G hG
    obtain ⟨j⟩ : Nonempty (G.Carrier ↪ κ.out) := (Cardinal.le_def _ _).mp
      (hG.trans_eq (Cardinal.mk_out κ).symm)
    let S : Set κ.out := Set.range j
    let e : G.Carrier ≃ S := Equiv.ofInjective j j.injective
    let gS : Group S := e.symm.group
    let E : @MulEquiv G.Carrier S _ gS.toMul := (e.symm.mulEquiv).symm
    let c : ActualD8PresentationCode κ := (S,actualD8MultiplicationGraph S gS)
    have hI : @SatisfiesActualD8GroupIdentities S gS :=
      @originalD8Identities_transport G.Carrier S _ gS E G.originalIdentities
    have hH : @SatisfiesActualElevenMaskHorn S gS :=
      @originalOneHorn_transport G.Carrier S _ gS E G.originalHorn
    let d : ActualD8RealizableCodes κ := ⟨c,⟨⟨gS,hI,hH,rfl⟩⟩⟩
    let K := actualD8PresentationHost d
    let W := actualD8ChosenPresentation d
    have hMul (a b : G.Carrier) :
        (E (a*b) : K.Carrier)=@Mul.mul K.Carrier K.instGroup.toMul (E a) (E b) := by
      let p : κ.out×κ.out×κ.out := ((E a).val,(E b).val,(E (a*b)).val)
      have hOld : p∈c.2 := by
        refine ⟨E a,E b,?_⟩
        exact congrArg (fun t : S=>((E a).val,(E b).val,t.val)) (E.map_mul a b)
      have hNew : p∈actualD8MultiplicationGraph d.val.1 W.group := W.graph.symm ▸ hOld
      obtain ⟨x,y,he⟩ := hNew
      have hx : (E a : K.Carrier)=x := Subtype.ext (congrArg (fun t : κ.out×κ.out×κ.out=>t.1) he)
      have hy : (E b : K.Carrier)=y := Subtype.ext (congrArg (fun t : κ.out×κ.out×κ.out=>t.2.1) he)
      rw [←hx,←hy] at he
      exact Subtype.ext (congrArg (fun t : κ.out×κ.out×κ.out=>t.2.2) he)
    let hom : G.Carrier →* K.Carrier := MonoidHom.mk' (fun x=>E x) hMul
    exact ⟨d,hom,E.injective⟩

theorem actualD8Presentation_cost_exists_le (κ : Cardinal.{u}) (hκ : Cardinal.aleph0≤κ) :
    ∃ c∈ActualD8HornHostCosts κ,c≤2^κ := by
  refine ⟨#(ActualD8RealizableCodes κ),⟨ActualD8RealizableCodes κ,
    actualD8PresentationHost,rfl,actualD8PresentationHost_covers κ⟩,?_⟩
  exact (Cardinal.mk_subtype_le _).trans_eq (actualD8PresentationCodes_card κ hκ)

end
end InvariantsUniversality.OneHornD8

#print axioms InvariantsUniversality.OneHornD8.actualD8Presentation_cost_exists_le
