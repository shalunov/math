import IU13BMountPolicyCodeAtoms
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

theorem Equipped.current (qw : M.mem q M.omega)
    (sm : M.Map s q M.two) (tm : M.Map t q M.omega)
    (bθ : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β)
    (gm : M.Map g M.omega (M.app Tower (M.succ β)))
    (truth : typeTruth M (M.app e.lang u) (M.app a₀.sats (M.succ β)) g (M.app e.payload u)) :
    e.atoms.node u s t ↔ M.mem (M.app a₀.marks (M.ordered s t)) (M.app e.lang u) ∧
      Current.NodeAt M q s t g := by
  have us := (a₀.atRank _ _).mpr ⟨β,bθ,db,(a₀.satMap.2 _ bθ).2,rfl⟩
  exact (e.auth _ _ _).trans (a₀.reg.payload qw sm tm us gm truth)

theorem Equipped.threshold (qw : M.mem q M.omega)
    (sm : M.Map s q M.two) (tm : M.Map t q M.omega) :
    ∃ ζ, M.mem ζ δ ∧ ∀ d u, M.mem ζ d → M.mem u e.atoms.types → M.atPair e.atoms.domain u d →
      ∀ a, M.atPair e.atoms.arity u a → M.sub (M.succ q) a →
        M.mem (M.app a₀.marks (M.ordered s t)) (M.app e.lang u) := by
  obtain ⟨ζ,zd,ready⟩ := Current.names_below a₀.inc a₀.stages qw sm tm
  obtain ⟨_,pc,fr,lang,_⟩ := a₀.reg.read qw sm tm
  refine ⟨ζ,zd,?_⟩
  intro d u lt ut dm a ar sa
  have kd := (ready _ lt (pair_domain e.dm dm).2).2.2
  exact (e.langs _ _ _ ut dm ar _).mpr ⟨⟨pc,lang _ _ kd⟩,fun _ h => sa _ (fr _ h)⟩

theorem Equipped.true_node (qw : M.mem q M.omega)
    (sm : M.Map s q M.two) (tm : M.Map t q M.omega) (vm : M.Map V q Γ)
    (bθ : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β)
    (gm : M.Map g M.omega (M.app Tower (M.succ β)))
    (tu : NativeRule6Tuple M Tree V q β g)
    (truth : typeTruth M (M.app e.lang u) (M.app a₀.sats (M.succ β)) g (M.app e.payload u))
    (n : e.atoms.node u s t) :
    M.mem (M.ordered (M.ordered s t) V) Tree :=
  (Current.node_iff vm gm tu).mp ((e.current qw sm tm bθ db gm truth).mp n).2

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
