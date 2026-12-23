module
public import ActualSourceDemandExact
public import MixedScaleDemandExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.ScaleDemandPool
open PacketCut PacketGraft MenuCut Unfold OpenReceiver MenuNormalization MenuTail OpenMenu ActualVariableCut
open IU.ValencyUpper
noncomputable section
variable {I : Type u} {κ m : Cardinal.{u}}

def startScale (_hκ : κ.IsSingular) (d : Cardinal.{u}) (_hd : d < κ)
    (f : I ↪ κ.ord.ToType) (i : I) : Cardinal.{u} :=
  Order.succ (max d (Ordinal.ToType.toOrd (f i)).val.card)

theorem startScale_lt (hκ : κ.IsSingular) (d : Cardinal.{u}) (hd : d < κ)
    (f : I ↪ κ.ord.ToType) (i : I) : startScale hκ d hd f i < κ :=
  hκ.isSuccLimit.succ_lt (max_lt hd (Cardinal.lt_ord.mp (Ordinal.ToType.toOrd (f i)).property))

theorem startScale_above (hκ : κ.IsSingular) (d : Cardinal.{u}) (hd : d < κ)
    (f : I ↪ κ.ord.ToType) (i : I) : d < startScale hκ d hd f i :=
  (le_max_left _ _).trans_lt (Order.lt_succ _)

theorem startScale_budget (hκ : κ.IsSingular) (d : Cardinal.{u}) (hd : d < κ)
    (f : I ↪ κ.ord.ToType) (b : Cardinal.{u}) :
    Cardinal.mk {i // startScale hκ d hd f i ≤ b} ≤ b := by
  have hB (i : I) (h : startScale hκ d hd f i ≤ b) :
      (Ordinal.ToType.toOrd (f i)).val < b.ord := by
    apply Cardinal.lt_ord.mpr
    exact (le_max_right _ _).trans_lt
      ((Order.lt_succ_iff_not_isMax.mpr (not_isMax _)).trans_le h)
  let g (i : {i // startScale hκ d hd f i ≤ b}) :
      {i : I // (Ordinal.ToType.toOrd (f i)).val < b.ord} := ⟨i.val,hB i.val i.property⟩
  exact (Cardinal.mk_le_of_injective (f:=g) (fun _ _ h =>
    Subtype.ext (congrArg (fun u : {i : I // (Ordinal.ToType.toOrd (f i)).val < b.ord} => u.val) h))).trans (mk_catalogueCut_le f b)

namespace SourceRoot
open VariableSourcePacket
variable {V B : Type u} (S : System V B) (r : V) (hc : S.incidence.Preconnected)
  (b₀ : Cardinal.{u}) (hF : CycleFree S.incidence)
variable {P : Palette.{u}} {κ m : Cardinal.{u}} (R : RootBridge S r hc) (L : ConeCoding.Laws S P κ m)
  (hm : m < b₀) (hb : ℵ₀ ≤ b₀) (hk : b₀ < κ)
local notation "D" => demand S r hc b₀ hF R L hm hb hk
local notation "F" => VariableSourceFrame.frame S r hc b₀
local notation "C" => choice S r hc b₀ hF R L hm hb

theorem child_card_le (j : (D).Index) (x : (D).X j) (d : DegreeCode κ)
    (hX : ((D).pkt j).exit x = some d) :
    Cardinal.mk ((D).Children ⟨j,x⟩) ≤ d.value := by
  let e := finalPoint S r hc b₀ hF R L hm hb hk j
  let z := (e.symm x).val
  let T := (D).Children ⟨j,x⟩
  have hp (i : T) : (orient S r hc).R (.inl z) i.val.val := by
    have he := i.property
    change up S r hc b₀ hF R L hm hb hk i.val = some ⟨j,x⟩ at he
    unfold up at he
    cases hu : (F).up i.val with
    | none =>
      rw [show VariableSourceFrame.up S r hc b₀ i.val = none from hu] at he
      cases he
    | some a =>
      rcases a with ⟨k,w⟩
      rw [show VariableSourceFrame.up S r hc b₀ i.val = some ⟨k,w⟩ from hu] at he
      have h := Option.some.inj he
      cases h
      change (orient S r hc).R (.inl ((e.symm (e w.val)).val)) i.val.val
      rw [e.symm_apply_apply]
      exact VariableSourceFrame.up_external S r hc b₀ hu
  have code (i : T) : ∃ t : B, i.val.val = .inr t ∧ (orient S r hc).R (.inl z) (.inr t) := by
    rcases he : i.val.val with (y|t)
    · have h := hp i
      rw [he] at h
      exact (show False from actual_wrapper_adj _ _ _ h).elim
    · exact ⟨t,rfl,he ▸ hp i⟩
  let w (i : T) : ChildTag S r hc z := ⟨(code i).choose,(code i).choose_spec.2⟩
  have hw (i : T) : i.val.val = Sum.inr (w i).val := (code i).choose_spec.1
  have hI : Function.Injective w := by
    intro a b h
    apply Subtype.ext (Subtype.ext _)
    exact (hw a).trans ((congrArg (fun u : ChildTag S r hc z => Sum.inr u.val) h).trans (hw b).symm)
  have hC : Cardinal.mk (ChildTag S r hc z) ≤ childWeight S r hc z := by
    let f (t : ChildTag S r hc z) : Σ t : ChildTag S r hc z, (S.piece t.val).neighborSet z :=
      let h := (show z ∈ (S.piece t.val).support from L.clears t.val ▸
        actual_wrapper_adj _ _ _ t.property)
      ⟨t,⟨h.choose,h.choose_spec⟩⟩
    exact Cardinal.mk_le_of_injective (f:=f) (fun a b h => congrArg Sigma.fst h)
  have hW : ∀ i : T, (D).scale i.val = d := fun i =>
    Option.some.inj (((D).tie i.property).symm.trans hX)
  by_cases hEmpty : IsEmpty T
  · simp
  · let i := (not_isEmpty_iff.mp hEmpty).some
    have he := (C i.val).parentCell
    have hI' : i.val.val = Sum.inr (w i).val := hw i
    have hh := he.resolve_left (fun h => by rw [hI'] at h; cases h.1)
    have hz : (C i.val).parent = z := by
      have hX := (C i.val).hP
      rw [← hh.1] at hX
      exact Sum.inl.inj ((orient S r hc).unique hX (hp i))
    have hv : ((D).scale i.val).value = (cutCell S r hc b₀ i.val.val).scale :=
      DegreeCode.value_encode κ _ (scale_lt_ambient S r hc b₀ hk hF L.valency_lt i.val.val)
    have hS : d.value = childWeight S r hc z := ((congrArg DegreeCode.value (hW i)).symm.trans
      (hv.trans (hh.2.1.trans (congrArg (childWeight S r hc) hz))))
    exact ((Cardinal.mk_le_of_injective hI).trans hC).trans_eq hS.symm

#print axioms child_card_le
end SourceRoot

#print axioms startScale_budget
end
end IU.Root.BlockIncidence.ScaleDemandPool
