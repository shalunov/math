import IU13BMountPolicyCodeExactSet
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

def Everywhere (e : Equipped a₀ Tree Subtype High Cap) (u : M.obj) :=
  ∀ β, M.mem (M.succ β) (M.succ θ) → M.mem δ β → ExactAt e β u

theorem Equipped.moves_all
    (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β)
    (ina : Inaccessible M d) (qw : M.mem q M.omega)
    (ut : M.mem u e.atoms.types) (ud : M.atPair e.atoms.domain u d)
    (ua : M.atPair e.atoms.arity u (M.succ q))
    (pd : M.mem Par (M.app W d)) (vd : M.mem a₀.var (M.app W d)) (ed : M.mem a₀.enc (M.app W d))
    (gm : M.Map g M.omega (M.app Tower (M.succ β)))
    (gt : typeTruth M (M.app e.lang u) (M.app a₀.sats (M.succ β)) g (M.app e.payload u))
    (moves : MovesAt a₀ β d q g) : Everywhere e u := by
  obtain ⟨_,_,_,_,_,uniform⟩ :=
    compile_all_ranks_named a₀.inc a₀.stages a₀.ord a₀.lev a₀.anchor a₀.high a₀.sy a₀.rawFree
      a₀.finite a₀.pool a₀.addr a₀.gl a₀.parδ a₀.varδ a₀.encδ a₀.prod a₀.lift a₀.dec
      (a₀.satMap.2 _ a₀.anchor).2 (fun _ _ b _ => a₀.ev _ _ b)
  obtain ⟨L,_,full⟩ := Rule5.original_rank_languages a₀.stages a₀.codes
  have dd := (pair_domain e.dm ud).2
  obtain ⟨C,c⟩ := M.cut (M.app L d) (push a₀.free (M.env q))
    (fun s => ∀ i, M.atPair (s 1) (s 0) i → M.mem i (s 2)) (by sets16410)
  obtain ⟨_,_,_,s,_,_,_,sc,_,_,_,_,_,_,_,_,sn,test⟩ :=
    uniform d q _ _ dd ina qw pd vd ed (full _ dd) c
  have sl : M.mem s (M.app e.lang u) := by
    obtain ⟨sm,sf⟩ := (c _).mp sc
    exact (e.langs _ _ _ ut ud ua _).mpr ⟨(full _ dd _).mp sm,fun _ h => below_top (sf _ h)⟩
  have hit := (gt s).mpr ⟨sl,(test _ _ bt db (a₀.satMap.2 _ bt).2 _ gm).2.1.mpr moves⟩
  intro α b a d' q' h ud' qw' ua' hm ht
  have dom := (map_at e.dm ud').symm.trans (map_at e.dm ud)
  have ar := M.succ_inj qw' qw ((map_at e.ar ua').symm.trans (map_at e.ar ua))
  subst q' d'
  exact (test _ _ b a (a₀.satMap.2 _ b).2 _ hm).2.1.mp ((ht _).mp hit).2

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
