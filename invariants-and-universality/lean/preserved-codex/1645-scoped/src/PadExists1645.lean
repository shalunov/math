import Pad1645

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645.Pad
open Cardinal IU1631 IU1632
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {a κ : Cardinal.{u}}

def lower (g : Color κ → Color a) (x : Val B κ) : Val B a :=
  x.mix fun i => pureColor B (g i)

theorem lower_agree (g : Color κ → Color a) (x y : Val B κ) :
    x.agree y ≤ (lower g x).agree (lower g y) := by
  refine iSup_le fun i => ?_
  exact Test.trans (inf_le_left.trans (x.mix_at (fun j => pureColor B (g j)) i))
    (inf_le_right.trans ((y.mix_at (fun j => pureColor B (g j)) i).trans_eq
      (Index.agree_symm _ _)))

theorem retract (e : Color a ↪ Color κ) (g : Color κ → Color a)
    (he : Function.LeftInverse g e) (x : Val B a) :
    lower g (WeakAscent.promote e x) = x := by
  apply Eq.symm
  apply partition_rigid
  intro i
  have h : x.piece i ≤ (WeakAscent.promote e x).piece (e i) :=
    le_iSup_of_le i (by rw [pureColor_at,inf_top_eq])
  exact le_iSup_of_le (e i) (le_inf h (by dsimp only; rw [he i,pureColor_at]; exact le_top))

def fromLE (B : Type u) [CompleteBooleanAlgebra B] (ha : ℵ₀ ≤ a) (hak : a ≤ κ) :
    Pad B a κ := by
  let _ : Nonempty (Color a) := colorNonempty ha
  have h : #(Color a) ≤ #(Color κ) := by rwa [mk_ord_toType,mk_ord_toType]
  let e := ((Cardinal.le_def _ _).mp h).some
  exact ⟨WeakAscent.promote e,lower (Function.invFun e),
    retract e _ (Function.leftInverse_invFun e.injective),WeakAscent.promote_agree e,lower_agree _⟩

end IU1645.Pad
end
#print axioms IU1645.Pad.fromLE
