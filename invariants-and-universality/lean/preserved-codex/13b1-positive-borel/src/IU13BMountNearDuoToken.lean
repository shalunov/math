import IU13BMountNearDuoReads
import IU13BMountNearDuoOperand
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


namespace Near
variable {Small Low Ω Zero One Two Three Four Five Six Seven Var namedδ Raw EncName Vt : M.obj}
namespace Branch

namespace Duo
open Rule5.Frame Rule5.Frame.Uniform
variable {W₀ z₀ z₁ k₀ b₀ : M.obj}

variable {c₀ : M.obj}
theorem symbol_lang (raw : PlainRaw a₀ q c₀)
    (dd : M.mem d δ) (kd : M.mem K (M.app W d)) (lang : LanguageRow a₀ q d L) :
    M.mem (Symbol a₀ c₀ K d) L := by
  have small := a₀.stages.mono a₀.inc.1.1 (at_top _ _) dd _ kd
  have dt := a₀.stages.ordinals a₀.inc.1.1 (at_top _ _) _ dd
  have nm := (pair_dict a₀ (a₀.pool _ small) (a₀.pool _ dt)).1
  apply (lang _).mpr
  refine ⟨⟨(a₀.prod _).mpr ⟨_,_,raw.1,nm,rfl⟩,c₀,dict a₀ K d,rfl,?_⟩,?_⟩
  · intro j y jy
    rcases tab_pair.mp jy with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact .inl kd
    exact .inr rfl
  intro i h
  obtain ⟨iw,hit⟩ := (a₀.lift _ _ raw.1 nm i).mp h
  exact raw.2 _ iw hit

theorem in_short (pr : ProgramAt a₀ (M.succ k) c₀ Require)
    (bt : M.mem (M.succ β) (M.succ θ)) (db : M.mem δ β)
    (gm : M.Map g M.omega (M.app Tower (M.succ β)))
    (gt : Loom.typeTruth M (M.app e.lang u) (M.app a₀.sats (M.succ β)) g (M.app e.payload u))
    (kw : M.mem k M.omega) (ut : M.mem u e.atoms.types) (ud : M.atPair e.atoms.domain u d)
    (ua : M.atPair e.atoms.arity u (M.succ (M.succ k)))
    (cut : Shorter e k u d x) (kd : M.mem (operand a₀ (M.succ k)) (M.app W d))
    (moves : MovesAt a₀ β d (M.succ k) g) :
    M.mem (Symbol a₀ c₀ (operand a₀ (M.succ k)) d) (M.app e.payload x) := by
  obtain ⟨xt,xd,xa,_,rc⟩ := cut
  have dd := (pair_domain e.dm ud).2
  have low := a₀.stages.mono a₀.inc.1.1 (at_top _ _) dd _ kd
  have row : LanguageRow a₀ (M.succ k) d (M.app e.lang x) := e.langs _ _ _ xt xd xa
  exact ((upper_short ut xt ua xa ud xd gt rc) _).mpr
    ⟨symbol_lang pr.1 dd kd row,accepts pr bt db dd low (M.laws.infinity.1.2 _ kw) gm moves⟩

end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
