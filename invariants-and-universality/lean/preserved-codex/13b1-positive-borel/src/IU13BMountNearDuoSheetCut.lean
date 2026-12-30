import IU13BMountNearDuoSheetRegistered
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
namespace Sheet
variable {Catalog Table : M.obj}
structure AtCut (e₁ : Equipped a₁ Tree Subtype High Cap)
    (d u R Z P f : M.obj) : Prop where
  arrow : Elementary M Z P f
  source : M.isTrans Z
  target : M.isTrans P
  below : M.mem d δ
  strong : Inaccessible M d
  rank : M.sub (M.app W d) Z
  fixed : ∀ x, M.mem x (M.app W d) → M.app f x = x
  rx : M.mem R Z
  ux : M.mem u Z
  types : M.mem e₁.atoms.types Z
  dom : M.mem e₁.atoms.domain Z
  arity : M.mem e₁.atoms.arity Z
  pay : M.mem e₁.payload Z
  high : M.mem e₁.atoms.high Z
  cap : M.mem e₁.atoms.cap Z
  subtype : M.mem e₁.atoms.subtype Z

variable (m₀ : AtCut e₁ d u R Z P f)
include m₀

theorem AtCut.nat (qw : M.mem q M.omega) : M.mem q Z ∧ M.app f q = q := by
  have qd := a₁.stages.ordinals a₁.inc.1.1 (below_top m₀.below) _
    (m₀.strong.1.1.1 _ m₀.strong.2.1 _ qw)
  exact ⟨m₀.rank _ qd,m₀.fixed _ qd⟩

theorem AtCut.plain (plain : Plain M a₁.rawStock a₁.free M.empty q p) :
    M.mem p Z ∧ M.app f p = p := by
  obtain ⟨⟨c,cr,rfl⟩,_⟩ := plain
  obtain ⟨W',lev⟩ := a₁.stages.restrict a₁.inc.1.1 m₀.below
  have tr := lev.trans m₀.strong.1.1 (at_top _ _)
  have pm := Rule5.rank_limit_closed_ordered lev m₀.strong.1.1 (Rule5.inaccessible_no_last_rank m₀.strong)
    (tr _ (parse_raw_rank m₀.strong lev a₁.sy) _ cr)
    (tr _ (Rule5.rank_omega_mem m₀.strong lev) _ M.laws.infinity.1.1)
  rw [←a₁.stages.agree lev a₁.inc.1.1 (below_top m₀.below) (at_top _ _)] at pm
  exact ⟨m₀.rank _ pm,m₀.fixed _ pm⟩

theorem AtCut.read (qw : M.mem q M.omega) (wt : M.mem w e₁.atoms.types)
    (ent : Entered e₁ f ξ q w) (sx : M.mem S Z)
    (plain : Plain M a₁.rawStock a₁.free M.empty q p)
    (law : ∀ v, M.mem v e₁.atoms.types → (M.atPair S v q ↔ M.mem p (M.app e₁.payload v)))
    (hit : M.atPair S w q) :
    M.atPair (M.app f S) w q := by
  obtain ⟨qx,eq⟩ := m₀.nat qw
  obtain ⟨px,pf⟩ := m₀.plain plain
  have bb := (ordered_parts m₀.target (m₀.target _ (m₀.arrow.1.2 _ m₀.pay).1 _ ent.2.2.2)).2
  have ans := payload_up m₀.arrow m₀.source m₀.target m₀.types m₀.pay sx qx px
    (fun _ h => (law _ h).mpr) e₁.pm ent.1 bb ent.2.2.2 (pf.symm ▸ (law _ wt).mp hit)
  rwa [eq] at ans
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
