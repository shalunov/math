import IU13BMountPolicyCodeBankTests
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

variable {νL bank η : M.obj}
variable (a₀ : Materials M δ W θ Tower νL Pool Par)

/-- The possible realization need not start at a successor height.
Pair all ranks containing the distinguished constant with their own satisfaction set. -/
theorem Materials.wide :
    ∃ Window, (∀ U S, M.atPair Window U S ↔ ∃ η, M.mem η (M.succ θ) ∧ M.mem δ η ∧
      M.atPair a₀.sats η S ∧ U = M.app Tower η) ∧
    Parser M δ W a₀.PP a₀.rawStock a₀.F a₀.enc Pool a₀.names a₀.var a₀.main a₀.glob Par a₀.codes a₀.free
      a₀.el a₀.er a₀.ml a₀.mr a₀.mkTag a₀.fl a₀.fr a₀.bd Window := by
  obtain ⟨_,tm⟩ := a₀.lev.1
  obtain ⟨X,r⟩ := M.relate (M.power (M.app Tower θ)) a₀.bound
    (push (M.succ θ) (push δ (push a₀.sats (M.env Tower))))
    (fun s => ∃ η, M.mem η (s 2) ∧ M.mem (s 3) η ∧
      M.atPair (s 4) η (s 1) ∧ M.atPair (s 5) η (s 0)) (by sets16410)
  change M.Rel _ _ X (fun U S => ∃ η, M.mem η (M.succ θ) ∧ M.mem δ η ∧
    M.atPair a₀.sats η S ∧ M.atPair Tower η U) at r
  have read U S : M.atPair X U S ↔ ∃ η, M.mem η (M.succ θ) ∧ M.mem δ η ∧
      M.atPair a₀.sats η S ∧ U = M.app Tower η := by
    constructor
    · intro h
      obtain ⟨_,_,u,s,e⟩ := r.1 _ h
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
      obtain ⟨η,ht,db,ss,tu⟩ := (r.2 _ _ u s).mp h
      exact ⟨η,ht,db,ss,(map_at tm tu).symm⟩
    rintro ⟨η,ht,db,ss,rfl⟩
    exact (r.2 _ _ ((M.laws.power_spec _ _).mpr (a₀.lev.sub_top a₀.ord ht))
      (pair_domain a₀.satMap ss).2).mpr ⟨η,ht,db,ss,(tm.2 _ ht).2⟩
  refine ⟨X,read,a₀.inc,a₀.stages,a₀.sy,a₀.rawFree,a₀.finite,a₀.pool,a₀.addr,a₀.gl,a₀.prod,
    a₀.lift,a₀.dec,⟨_,_,(read _ _).mpr ⟨_,a₀.anchor,below_top a₀.high,(a₀.satMap.2 _ a₀.anchor).2,rfl⟩⟩,?_⟩
  intro U S h
  obtain ⟨η,ht,db,ss,rfl⟩ := (read _ _).mp h
  refine ⟨a₀.lev.trans a₀.ord ht,a₀.lev.ordinals a₀.ord ht _ db,?_,a₀.ev _ _ ht ss⟩
  rw [←a₀.lev.agree a₀.stages a₀.ord (below_top (below_le a₀.ord ht db)) (at_top _ _)]
  exact a₀.lev.mono a₀.ord ht db

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
