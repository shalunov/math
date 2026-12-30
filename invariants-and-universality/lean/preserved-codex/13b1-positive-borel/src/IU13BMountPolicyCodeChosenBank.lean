import IU13BMountPolicyCodeDomainBank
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

theorem Equipped.chosen_bank
    (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β) (qw : M.mem q M.omega)
    (gm : M.Map g M.omega (M.app Tower (M.succ β)))
    (ina : Inaccessible M d) (pd : M.mem Par (M.app W d))
    (vd : M.mem a₀.var (M.app W d)) (ed : M.mem a₀.enc (M.app W d))
    (bank : BankIssue a₀ β g q d)
    (ut : M.mem u e.atoms.types) (ud : M.atPair e.atoms.domain u d)
    (ua : M.atPair e.atoms.arity u (M.succ q))
    (truth : typeTruth M (M.app e.lang u) (M.app a₀.sats (M.succ β)) g (M.app e.payload u)) :
    M.mem u e.atoms.elastic ∧ Everywhere e u := by
  obtain ⟨a,L,Lq,B,Signed,cut,full,clip,low,_,_,supports⟩ := bank
  obtain ⟨b,short⟩ := M.cut (M.app e.payload u) (push a₀.free (M.env q))
    (fun s => ∀ i, M.atPair (s 1) (s 0) i → M.mem i (s 2)) (by sets16410)
  change ∀ p, M.mem p b ↔ M.mem p (M.app e.payload u) ∧ Rule5FreeInPrefix M a₀.free p q at short
  have dd := (pair_domain e.dm ud).2
  have same p (pf : Rule5FreeInPrefix M a₀.free p q) :
      M.mem p (M.app e.lang u) ↔ M.mem p (M.app Lq d) := by
    rw [e.langs _ _ _ ut ud ua,clip _ dd,full _ dd]
    exact ⟨fun h => ⟨h.1,pf⟩,fun h => ⟨h.1,fun _ a => below_top (pf _ a)⟩⟩
  have small : typeTruth M (M.app Lq d) (M.app a₀.sats (M.succ β)) g b := by
    intro p
    rw [short,truth]
    have pf (h : M.mem p (M.app Lq d)) := ((clip _ dd _).mp h).2
    exact ⟨fun ⟨⟨h,s⟩,f⟩ => ⟨(same p f).mp h,s⟩,fun ⟨h,s⟩ => ⟨⟨(same p (pf h)).mpr h,s⟩,pf h⟩⟩
  have incδ : M.sub (M.app W δ) (M.app Tower (M.succ β)) := by
    rw [← a₀.lev.agree a₀.stages a₀.ord (below_top (below_le a₀.ord bt (below_top db))) (at_top _ _)]
    exact a₀.lev.mono a₀.ord bt (below_top db)
  have bθ := below_top (below_le a₀.ord bt (at_top _ _))
  have lo := a₀.ev _ _ bθ (a₀.satMap.2 _ bθ).2
  obtain ⟨move,_,tests,_⟩ := uniform_selected_tests a₀.inc a₀.stages a₀.ord a₀.lev bt db ina
    a₀.sy a₀.finite a₀.addr a₀.pool a₀.prod a₀.lift full clip qw cut low a₀.gl a₀.dec lo a₀.rawFree
    gm supports rfl dd pd vd ed a₀.anchor a₀.high (a₀.satMap.2 _ a₀.anchor).2
    (fun _ _ sc _ => a₀.ev _ _ sc) a₀.tables (a₀.satMap.2 _ bt).2 small short
    (Rule5.native_largest_formula_realized a₀.ord a₀.lev bt)
    (Rule5.native_rank_inaccessible_true a₀.inc a₀.stages incδ)
  exact ⟨((rule5_selected_elastic_iff e.dcp e.ar ut qw ua truth).trans
    (Rule5.tests_restrict same)).mpr tests,e.moves_all bt db ina qw ut ud ua pd vd ed gm truth move⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
