import IU13BMountPolicyCodeRoot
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

variable {σ d₁ d₂ η args : M.obj}

theorem Equipped.row (ut : M.mem u e.atoms.types) (ar : M.atPair e.atoms.arity u q)
    (hs : M.mem η (M.succ θ)) (gm : M.Map g M.omega (M.app Tower η))
    (truth : typeTruth M (M.app e.lang u) (M.app a₀.sats η) g (M.app e.payload u)) :
    ∃ args, M.Map args q (M.app Tower η) ∧ (∀ i, M.mem i q → M.app args i = M.app g i) ∧
      M.atPair e.realTable u (M.ordered η args) := by
  obtain ⟨_,lm⟩ := a₀.lev.1
  exact native_rule6_realization_of_truth e.cellProd e.pairProd e.real ut (pair_domain e.ar ar).2 hs
    (a₀.lev.sub_top a₀.ord hs) (lm.2 _ hs).2 ar (e.lm.2 _ ut).2 (e.pm.2 _ ut).2
    (a₀.satMap.2 _ hs).2 gm truth

theorem Equipped.cross
    (ut : M.mem u e.atoms.types) (wt : M.mem w e.atoms.types)
    (ua : M.atPair e.atoms.arity u (triple M k)) (wa : M.atPair e.atoms.arity w (M.succ (M.succ k)))
    (ud : M.atPair e.atoms.domain u d₂) (wd : M.atPair e.atoms.domain w d₁) (lt : M.mem d₁ d₂)
    (ht : M.mem (triple M β) (M.succ θ))
    (p : Perm M (M.succ (M.succ k)) σ)
    (kw : M.mem k M.omega) (vm : M.Map V (M.succ k) Γ)
    (gm : M.Map g M.omega (M.app Tower (triple M β)))
    (hm : M.Map h M.omega (M.app Tower (M.succ β)))
    (fm : M.Map f M.omega (M.app Tower (triple M β)))
    (prev : NativeRule6Tuple M Tree V k β g) (next : NativeRule6Tuple M Tree V (M.succ k) β h)
    (shift : ∀ i, M.mem i (M.succ (M.succ k)) → M.app f i = M.app g (M.app σ i))
    (old : typeTruth M (M.app e.lang w) (M.app a₀.sats (triple M β)) f (M.app e.payload w))
    (new : typeTruth M (M.app e.lang u) (M.app a₀.sats (M.succ β)) h (M.app e.payload u)) :
    M.atPair e.atoms.exceeds u w := by
  obtain ⟨_,lm⟩ := a₀.lev.1
  have bt := below_top (below_le a₀.ord (below_top (below_le a₀.ord ht (at_top _ _))) (at_top _ _))
  obtain ⟨a,am,ra,realA⟩ := e.row wt wa ht fm old
  obtain ⟨b,bm,rb,realB⟩ := e.row ut ua bt hm new
  exact crossing_permutation e.ext ut wt ua wa ud wd lt (ordinal_le a₀.ord bt) (ordinal_le a₀.ord ht)
    (at_top _ _) (lm.2 _ bt).2 am bm p kw vm gm hm prev next
    (fun i hi => (ra i hi).trans (shift i hi)) rb realA realB

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
