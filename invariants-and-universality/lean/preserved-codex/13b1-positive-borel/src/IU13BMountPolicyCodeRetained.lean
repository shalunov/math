import IU13BMountPolicyCodeStrongReply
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

variable {e : Equipped a₀ Tree Subtype High Cap}

variable {Worlds νH τ ξ ψ : M.obj}

variable {p₀ : Policy e Clock νH} {r₀ : GStarRound M}

variable {hist : M.obj}

theorem OddComparison.retained (cmp : OddComparison e νH k X s t u d x τ w g h)
    (gap : M.mem (M.succ (triple M νL)) νH) (ht : M.mem (M.succ νH) (M.succ θ))
    (tree : M.mem Tree (M.app Tower νL)) (kw : M.mem k M.omega)
    (vm : M.Map X k Γ) (node : M.mem (M.ordered (M.ordered s t) X) Tree) :
    ∀ i, M.mem i (M.succ (M.succ k)) → M.mem (M.app h i) (M.app Tower (M.succ (M.succ νL))) := by
  have lt := (ordinal_le a₀.ord ht).1 _ (below_top gap) _ (at_top _ _)
  have cut := below_top (below_le a₀.ord (below_top (below_le a₀.ord ht lt)) (at_top _ _))
  have bp := below_top (at_top M νL)
  have up := a₀.lev.mono a₀.ord cut bp _ tree
  have tr := a₀.lev.trans a₀.ord cut
  have vx := (Current.fields tr (tr _ up _ node)).2
  intro i ik
  rcases (M.mem_succ _ _).mp ik with past|rfl
  · rcases M.pred _ (M.omega_ord.1 _ (M.laws.infinity.1.2 _ kw) _ past) with rfl|⟨j,_,rfl⟩
    · rw [map_at cmp.lowerMap cmp.lowerTuple.1]; exact up
    have jk := below_le (ord_mem M.omega_ord kw) past (at_top _ _)
    rw [map_at cmp.lowerMap (cmp.lowerTuple.2.1 _ _ jk (vm.2 _ jk).2)]
    exact tr _ vx _ (vm.2 _ jk).2
  rw [map_at cmp.lowerMap cmp.lowerTuple.2.2]
  exact a₀.lev.ordinals a₀.ord cut _ bp

theorem Equipped.enlarge (ut : M.mem u e.atoms.types) (wt : M.mem w e.atoms.types)
    (ud : M.atPair e.atoms.domain u d) (wd : M.atPair e.atoms.domain w τ)
    (ua : M.atPair e.atoms.arity u q) (wa : M.atPair e.atoms.arity w q)
    (dt : M.mem d τ)
    (su : typeTruth M (M.app e.lang u) Sat f (M.app e.payload u))
    (sw : typeTruth M (M.app e.lang w) Sat f (M.app e.payload w)) :
    M.sub (M.app e.payload u) (M.app e.payload w) := by
  have tr := below_top (pair_domain e.dm wd).2
  intro z zu
  obtain ⟨l,b⟩ := (su _).mp zu
  obtain ⟨⟨zc,c,m,eq,r⟩,bound⟩ := (e.langs _ _ _ ut ud ua z).mp l
  refine (sw z).mpr ⟨(e.langs _ _ _ wt wd wa z).mpr ⟨⟨zc,c,m,eq,?_⟩,bound⟩,b⟩
  intro j a h
  rcases r _ _ h with i|rfl
  · exact .inl (a₀.stages.mono a₀.inc.1.1 tr dt _ i)
  exact .inl (a₀.stages.ordinals a₀.inc.1.1 tr _ dt)

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
