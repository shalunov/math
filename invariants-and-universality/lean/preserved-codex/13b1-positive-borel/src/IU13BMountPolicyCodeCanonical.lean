import IU13BMountPolicyCodeElasticReply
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

variable {η bank : M.obj}

theorem last_level (o : M.Ordinal θ) (v : levels M θ Tower)
    (b : M.mem (M.succ β) (M.succ θ)) :
    MaxOrdinal M (M.app Tower (M.succ β)) β := by
  have ob := ordinal_le o b
  refine ⟨ord_mem ob (at_top M β),v.ordinals o b _ (at_top M β),?_⟩
  intro y m oy
  exact Or.symm ((M.mem_succ _ _).mp (Rule5.ordinal_in_actual_rank o v b oy m))

theorem Equipped.canonical (seven : RuleSeven e)
    (wt : M.mem w e.atoms.types) (ar : M.atPair e.atoms.arity w (M.succ (M.succ k)))
    (kw : M.mem k M.omega)
    (ht : M.mem (triple M β) (M.succ θ)) (db : M.mem δ β)
    (tree : M.mem Tree (M.app Tower β))
    (fm : M.Map f M.omega (M.app Tower (triple M β)))
    (tu : NativeRule6Tuple M Tree X k β f)
    (old : typeTruth M (M.app e.lang w) (M.app a₀.sats (triple M β)) f (M.app e.payload w)) :
    M.atPair e.atoms.high w (M.succ k) ∧ M.atPair e.atoms.cap w (M.succ k) := by
  have above := below_top (below_top (below_top db))
  obtain ⟨h,c⟩ := e.seven seven wt ar (M.laws.infinity.1.2 _ kw) ht above fm old
  rw [map_at fm tu.1,map_at fm tu.2.2] at h
  rw [map_at fm tu.2.2] at c
  have last := last_level a₀.ord a₀.lev ht
  have ob := ord_mem (ord_mem last.1 (at_top _ _)) (at_top _ _)
  exact ⟨h.mpr ⟨ob,db,BoundBy.complete a₀.ord a₀.lev ht tree⟩,c.mpr ⟨ob,last⟩⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
