import IU13BMountPolicyCodeJoint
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

variable {νL : M.obj}

variable {Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par}

variable (e : Equipped a₀ Tree Subtype High Cap)

variable {Worlds νH τ ξ ψ : M.obj}

open Rule5.Scope
variable {PS PR B' D' : M.obj}

variable {C₀ Low Small t₃ t₄ t₅ t₆ t₇ : M.obj}

def Coincide (M : ZFCModel.{0}) (U Low Small m S T c : M.obj) :=
  ∀ f, M.mem f Low → Valid M U Low Small M.omega M.empty M.one f →
    (ScopedTaggedRead M Small M.empty M.one S (M.ordered c m) f ↔
      ScopedTaggedRead M Small M.empty M.one T (M.ordered c m) f)

/-- Disagreement is tested inside the original model, including all its
assignment codes. No external well-foundedness of the parser is needed. -/
theorem packed_induction (km : M.Map K Raw M.omega)
    (step : ∀ c, M.mem c Raw → (∀ b, M.mem b Raw → M.mem (M.app K b) (M.app K c) →
      Coincide M U Low Small m S T b) → Coincide M U Low Small m S T c)
    (cr : M.mem c Raw) : Coincide M U Low Small m S T c := by
  obtain ⟨D,cut⟩ := M.cut M.omega (push K (push Raw (push Low (push Small (push m
    (push S (push T (push M.omega (push M.empty (M.env M.one))))))))))
    (fun r => ∃ b v, v = M.ordered b (r 5) ∧ M.mem b (r 2) ∧ M.atPair (r 1) b (r 0) ∧
      ¬ ∀ f, M.mem f (r 3) → Valid M (r 3) (r 3) (r 4) (r 8) (r 9) (r 10) f →
        (ScopedTaggedRead M (r 4) (r 9) (r 10) (r 6) v f ↔
         ScopedTaggedRead M (r 4) (r 9) (r 10) (r 7) v f))
    (by unfold Rule5.Scope.Valid ReadValue ScopedTaggedRead ScopedTaggedSlot; sets16410)
  change ∀ n, M.mem n D ↔ M.mem n M.omega ∧ ∃ b v, v = M.ordered b m ∧ M.mem b Raw ∧ M.atPair K b n ∧
    ¬ ∀ f, M.mem f Low → Valid M U Low Small M.omega M.empty M.one f →
      (ScopedTaggedRead M Small M.empty M.one S v f ↔ ScopedTaggedRead M Small M.empty M.one T v f) at cut
  apply Classical.byContradiction
  intro bad
  have atD {b} (br : M.mem b Raw) (fail : ¬ Coincide M U Low Small m S T b) :
      M.mem (M.app K b) D :=
    (cut _).mpr ⟨(km.2 _ br).1,b,_,rfl,br,(km.2 _ br).2,fail⟩
  obtain ⟨n,nd,least⟩ := M.laws.foundation D (nonempty_set (atD cr bad))
  obtain ⟨_,b,_,rfl,br,read,fail⟩ := (cut _).mp nd
  apply fail
  apply step _ br
  intro a ar lt
  rw [map_at km read] at lt
  exact Classical.byContradiction fun h => least _ lt (atD ar h)

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
