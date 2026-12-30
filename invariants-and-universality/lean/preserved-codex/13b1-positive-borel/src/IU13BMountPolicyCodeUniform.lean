import IU13BMountPolicyCodeBody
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

theorem many_node (tr : ∀ U Sat, M.atPair Window U Sat → M.isTrans U)
    (constant : Constant M Var Nm Global (M.ordered s t))
    (seen : ∀ U Sat, M.atPair Window U Sat → M.mem (M.ordered s t) U)
    (qw : M.mem q M.omega) :
    Uniformly M Raw Idx Window Free Nm (fun _ => Current.NodeAt M q s t)
      (fun j => M.mem j (M.succ q)) := by
  have test := many_and rows (entry rows vars tr constant seen) (collect_slots rows vars qw)
  have deny := forAll rows (A := fun j => M.mem j (M.succ q)) (many_not rows test)
    (fun _ g u => ¬ Body M (M.ordered s t) q g u) (by
      intro U Sat us g gm u hu f fm sh
      exact not_congr (shift_body qw (tr _ _ us) gm hu fm sh)) (by
      intro j jw h
      rcases h with a|a
      · have e := pred_lt (M.laws.infinity.1.2 _ M.laws.infinity.1.1) a
        have eq := ((M.mem_succ _ _).mp e).resolve_left (M.laws.empty_spec j)
        exact eq.symm ▸ zero_successor qw
      exact pred_lt (M.laws.infinity.1.2 _ qw) a)
  apply (many_not rows deny).change _ (fun _ _ h => h)
  intro U Sat us g gm
  rw [node_body (tr _ _ us) gm]
  exact ⟨fun p => Classical.byContradiction (fun no => p (fun u hu a => no ⟨u,hu,a⟩)),
    fun ⟨u,hu,h⟩ p => p u hu h⟩

theorem compile_node (tr : ∀ U Sat, M.atPair Window U Sat → M.isTrans U)
    (constant : Constant M Var Nm Global (M.ordered s t))
    (seen : ∀ U Sat, M.atPair Window U Sat → M.mem (M.ordered s t) U)
    (qw : M.mem q M.omega) :
    ∃ mark, ∀ U Sat, M.atPair Window U Sat →
      Compiled M Raw U Sat Free Nm (M.succ q) mark (Current.NodeAt M q s t) :=
  finish_many rows (many_node rows vars tr constant seen qw) (fun _ _ h => h)

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
