import IU13BMountPolicyCodeExactDomain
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

def Restriction (e : Equipped a₀ Tree Subtype High Cap) (β E : M.obj) :=
  ∀ u, M.mem u E ↔ M.mem u e.atoms.elastic ∧ ExactAt e β u

theorem Equipped.restriction (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β) :
    ∃ E, Restriction e β E := by
  obtain ⟨A,reads⟩ := a₀.move_graph bt db
  obtain ⟨E,r⟩ := M.cut e.atoms.elastic
    (push M.omega (push e.atoms.domain (push e.atoms.arity (push (M.app Tower (M.succ β))
      (push e.lang (push e.payload (push (M.app a₀.sats (M.succ β)) (M.env A))))))))
    (fun s => NamedAt M (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 0))
    (by unfold NamedAt; sets16410)
  change ∀ u, M.mem u E ↔ M.mem u e.atoms.elastic ∧
    NamedAt M M.omega e.atoms.domain e.atoms.arity (M.app Tower (M.succ β)) e.lang e.payload
      (M.app a₀.sats (M.succ β)) A u at r
  refine ⟨E,fun u => (r u).trans (and_congr_right fun _ => ?_)⟩
  constructor
  · intro h d q g ud qw ar gm truth
    have m := pair_domain e.dm ud
    obtain ⟨_,rfl,w⟩ := h d q _ g _ _ ud qw rfl ar gm (e.lm.2 _ m.1).2 (e.pm.2 _ m.1).2 truth
    exact (reads _ _ _ m.2 qw gm).mp w
  intro h d q m g C B ud qw eq ar gm lang pay test
  subst m
  refine ⟨_,rfl,(reads _ _ _ (pair_domain e.dm ud).2 qw gm).mpr (h _ _ _ ud qw ar gm ?_)⟩
  rw [map_at e.lm lang,map_at e.pm pay]
  exact test

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
