import IU222JointAnchor
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Stopping
set_option maxHeartbeats 6500000
variable {P Q U : Real M → Prop} {X Y : Real M → Real M} {J F H : Real M → N M}
    {T : N M → Real M → Prop} {B R : N M → Real M → N M}
    {a b c d i j k m n o l q z : N M} {r s : Real M}


def off (U : Real M → Prop) (F : Real M → N M) (r : Real M) :=
  if U r then 0 else F r

def bill (z : N M) (J F : Real M → N M) (r : Real M) :=
  weighted (IU823FO.cut z (J r)) (F r)

def Known (P : Real M → Prop) (X Y : Real M → Real M) (i : N M) (J : Real M → N M) :=
  ∀ r s, P r → P s → Y r = Y s → Agree (X r) (X s) i → J r = J s

theorem offD (u : Region M U) (f : IndexD M F) : IndexD M (off U F) :=
  fun r => Num.cond (u r) (Num.const _) (f r)

theorem off_le (U : Real M → Prop) (F : Real M → N M) (r : Real M) : off U F r ≤ F r := by
  unfold off; split
  · exact zle _
  exact refl _

theorem billD (z : N M) (v : IndexD M J) (f : IndexD M F) : IndexD M (bill z J F) :=
  fun r => weightedD ((Num.const z).cut (v r)) (f r)

theorem rest (w : a ≤ z) : plus a (IU823FO.cut z a) = z := by
  obtain ⟨i,rfl⟩ := IU821FO.apart w
  rw [cut_plus]

theorem rest_le (w : a ≤ z) : IU823FO.cut z a ≤ z := ll (leQ _ _) (.inl (rest w))

theorem complement_charge (ad : AD M) (q : Region M Q) (u : Region M U) (w : a ≤ z)
    (e : Under (timesCost z (testCost U Q)) (timesCost a (units Q))) :
    Under (timesCost (IU823FO.cut z a) (units Q)) (timesCost z (units (fun r => Q r ∧ ¬ U r))) := by
  have t := (units_ad ad).split (P:=fun r => Q r ∧ U r) (Q:=fun r => Q r ∧ ¬U r)
    (fun r => (q r).and (u r)) (fun r => (q r).and (u r).neg) q
    (fun _ v g => g.2 v.2) (fun r => ⟨fun v =>
      if h : U r then .inl ⟨v,h⟩ else .inr ⟨v,h⟩,fun v => v.elim And.left And.left⟩)
  apply Under.cancel (R:=timesCost a (units Q))
  refine (exact_under (T:=timesCost z (units Q)) (fun k => ?_)).trans
    ((t.1.scale z).trans ((exact_under (fun k => ?_)).trans
      (e.add (under_refl (timesCost z (units (fun r => Q r ∧ ¬U r)))))))
  · unfold addCost timesCost; rw [← wt_left_add,rest w]; exact refl _
  unfold addCost timesCost testCost; rw [wt_add]; exact refl _

end Stopping
end IU222FO.Decode
