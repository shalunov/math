import IU13BMountPolicyCodeDisj
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000

open IU13B1.RankClock IU13B1.RankClock.Rule5.Frame IU13B1.RankClock.Rule5.Frame.Uniform
namespace NodeCode
variable {Prod Raw Idx Window Free Nm Var Global q α β key : M.obj}

variable (rows : Rule5.Frame.Uniform.Family M Prod Raw Idx Window Free Nm Var Global)
    (vars : Variables M Var Nm Global)
include rows vars

theorem entry (tr : ∀ U Sat, M.atPair Window U Sat → M.isTrans U)
    (constant : Constant M Var Nm Global key) (seen : ∀ U Sat, M.atPair Window U Sat → M.mem key U) :
    Uniformly M Raw Idx Window Free Nm
      (fun _ f => M.atPair (M.app f M.one) key (M.app f M.empty)) (fun j => M.mem j M.two) := by
  obtain ⟨φ,read⟩ := Rule5.Scope.ciEntry 0 1 2
  let slots : Nat → Slot M := fun
    | 0 => .bound M.one
    | 1 => .name key
    | _ => .bound M.empty
  have z := M.laws.infinity.1.1
  have one := M.laws.infinity.1.2 _ z
  have two := M.laws.infinity.1.2 _ one
  have ok : ∀ i, (slots i).ok Var Nm Global M.two := by
    rintro (_|(_|i))
    · exact at_top M M.one
    · exact constant
    exact below_top (at_top M M.empty)
  apply (many_formula rows vars φ two slots ok).change _ (fun _ _ h => h)
  intro U Sat us f fm
  apply read M U (tr _ _ us) (fun i => (slots i).read f)
  rintro (_|(_|i))
  · exact (fm.2 _ one).1
  · exact seen _ _ us
  exact (fm.2 _ z).1

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
