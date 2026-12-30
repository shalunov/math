import IU13BMountPolicyCodeCompare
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

open Rule5.HistoryMark Rule5.Scope
variable {EncName Pool Names namedδ Par Codes FF EL ER ML MR Mk Fl Fr Bdy Sats Tower θ Sat mark : M.obj}

variable (rows : Rule5.Frame.Uniform.Family M Prod Raw Idx Window Free Nm Var Global)
    (vars : Variables M Var Nm Global)
include rows vars

theorem compile_test {R : M.obj → M.obj → M.obj → M.obj → Prop}
    (laws : ∃ φ, ∀ U, M.isTrans U → ∀ r : Nat → M.obj, (∀ i, M.mem (r i) U) →
      (sharpClassSat M.mem (fun y => M.mem y U) r φ ↔ R U (r 0) (r 1) (r 2)))
    (stage : ∀ U Sat, M.atPair Window U Sat → M.isTrans U ∧ M.mem δ U)
    (ct : Constant M Var Nm Global δ) (qw : M.mem q M.omega) :
    ∃ p, ∀ U Sat, M.atPair Window U Sat → Compiled M Raw U Sat Free Nm (M.succ q) p
      (fun f => R U δ (M.app f M.empty) (M.app f q)) := by
  obtain ⟨φ,read⟩ := laws
  let slots : Nat → Slot M := fun
    | 0 => .name δ
    | 1 => .bound M.empty
    | _ => .bound q
  have ok : ∀ i, (slots i).ok Var Nm Global (M.succ q) := by
    rintro (_|(_|i))
    · exact ct
    · exact zero_successor qw
    exact at_top _ _
  refine finish_many rows ((many_formula rows vars φ (M.laws.infinity.1.2 _ qw) slots ok).change
    (T' := fun U f => R U δ (M.app f M.empty) (M.app f q)) ?_ (fun _ _ h => h)) (fun _ _ h => h)
  intro U Sat us f fm
  apply read U (stage _ _ us).1 (fun i => (slots i).read f)
  rintro (_|(_|i))
  · exact (stage _ _ us).2
  · exact (fm.2 _ M.laws.infinity.1.1).1
  exact (fm.2 _ qw).1

theorem two_tests
    (stage : ∀ U Sat, M.atPair Window U Sat → M.isTrans U ∧ M.mem δ U)
    (ct : Constant M Var Nm Global δ) (qw : M.mem q M.omega) :
    ∃ p c, ∀ U Sat, M.atPair Window U Sat →
      Compiled M Raw U Sat Free Nm (M.succ q) p (fun f => Tall M U δ (M.app f M.empty) (M.app f q)) ∧
      Compiled M Raw U Sat Free Nm (M.succ q) c (fun f => Latest M U (M.app f q)) := by
  obtain ⟨φ,h⟩ := tall_code 0 1 2
  obtain ⟨ψ,l⟩ := latest_code 2
  obtain ⟨p,a⟩ := compile_test rows vars (R := Tall M) ⟨φ,h M⟩ stage ct qw
  obtain ⟨c,b⟩ := compile_test rows vars (R := fun U _ _ y => Latest M U y) ⟨ψ,l M⟩ stage ct qw
  exact ⟨p,c,fun _ _ us => ⟨a _ _ us,b _ _ us⟩⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
