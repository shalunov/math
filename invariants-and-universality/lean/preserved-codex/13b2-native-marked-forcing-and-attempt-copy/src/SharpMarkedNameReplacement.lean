import SharpMarkedWitnessBank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj} {B : V.obj}

def sharpRangeSlots : Nat → Nat
  | 0 => 1 | 1 => 0 | n+2 => n+3

def sharpFNameRange (f : Formula) : Formula :=
  sharpFEx (sharpFAnd (.mem 0 2) (sharpRename sharpRangeSlots f))

theorem sharp_sat_name_range (M : Presentation O) (g : Generic O S)
    (f : Formula) (τ : V.obj) (s : Nat → V.obj) (y : (extension M g).obj) :
    sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B)
      (push y (g.name ∘ push τ s)) (sharpFNameRange f) ↔
    ∃ x, sharpMarkedGenericImage M g B x ∧ (extension M g).mem x (g.name τ) ∧
      sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B) (push y (push x (g.name ∘ s))) f := by
  unfold sharpFNameRange
  rw [sharp_sat_exist_class]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  rw [sharp_sat_and_class]
  have e : push x (push y (g.name ∘ push τ s)) ∘ sharpRangeSlots = push y (push x (g.name ∘ s)) := by
    funext i; rcases i with _|_|i <;> rfl
  exact and_congr Iff.rfl ((sharp_class_rename _ _ _ _ _).trans (e ▸ Iff.rfl))

theorem sharp_marked_name_image_replacement (M : Presentation O) (g : Generic O S)
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    {τ : V.obj} (tc : sharpLiteralConstructible V B τ)
    (s : Nat → V.obj) (sc : ∀ n, sharpLiteralConstructible V B (s n)) (f : Formula)
    (unique : ∀ x y z : (extension M g).obj, (extension M g).mem x (g.name τ) →
      sharpMarkedGenericImage M g B y → sharpMarkedGenericImage M g B z →
      sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B) (push y (push x (g.name ∘ s))) f →
      sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B) (push z (push x (g.name ∘ s))) f → y = z) :
    ∃ Y, sharpLiteralConstructible V B Y ∧ ∀ y : (extension M g).obj,
      (extension M g).mem y (g.name Y) ↔ sharpMarkedGenericImage M g B y ∧
        ∃ x, (extension M g).mem x (g.name τ) ∧
          sharpClassSat (extension M g).mem (sharpMarkedGenericImage M g B)
            (push y (push x (g.name ∘ s))) f := by
  obtain ⟨a,U,oa,hU,tu,_⟩ := sharp_marked_two_members tc tc
  have uc := sharp_marked_stage_is_member oa hU
  have tr := sharp_marked_stage_transitive oa hU
  have stock := sharp_name_stock_of_transitive (O := O) tr
  obtain ⟨W,wc,bank⟩ := sharp_marked_force_witness_bank M pc lc uc s sc f
  obtain ⟨Y,yc,ry⟩ := sharp_marked_collect_from_ground_stock M g pc lc wc (push τ s)
    (fun n => by cases n with | zero => exact tc | succ n => exact sc n) (sharpFNameRange f)
  refine ⟨Y,yc,fun y => (ry y).trans ?_⟩
  rw [sharp_sat_name_range]
  constructor
  · rintro ⟨⟨b,bw,rfl⟩,x,_,xt,h⟩
    exact ⟨⟨b,sharp_literal_constructible_transitive V B _ _ wc bw,rfl⟩,x,xt,h⟩
  · rintro ⟨⟨z,zc,rfl⟩,x,xt,h⟩
    have xi : sharpMarkedGenericImage M g B x :=
      sharp_marked_generic_image_transitive M g B ⟨τ,tc,rfl⟩ xt
    obtain ⟨b,q,qg,edge,rfl⟩ := (g.members (show g.Domain from x) τ).mp xt
    have bU := stock q b τ tu ⟨q,⟨g.valid q qg,g.valid q qg,O.refl q (g.valid q qg)⟩,edge⟩
    have bc := sharp_literal_constructible_transitive V B _ _ uc bU
    have e (z : V.obj) :
        g.name ∘ push z (push b s) = (push (g.name z) (push (g.name b) (g.name ∘ s)) : Nat → (extension M g).obj) := by
      funext i; rcases i with _|_|i <;> rfl
    have truth (z : V.obj) (zc : sharpLiteralConstructible V B z) :=
      e z ▸ sharp_marked_actual_ordinary_truth M g pc lc f (push z (push b s)) (fun n => by
        rcases n with _|_|n
        · exact zc
        · exact bc
        · exact sc n)
    obtain ⟨p,pg,fp⟩ := (truth z zc).mp h
    obtain ⟨d,dW,fd⟩ := bank b p bU (g.valid p pg) ⟨z,zc,fp⟩
    have dc := sharp_literal_constructible_transitive V B _ _ wc dW
    have same := unique _ _ _ xt ⟨d,dc,rfl⟩ ⟨z,zc,rfl⟩ ((truth d dc).mpr ⟨p,pg,fd⟩) h
    exact ⟨⟨d,dW,same⟩,g.name b,xi,xt,h⟩

end IU13B2.Dyadic.InternalTree.Loom
