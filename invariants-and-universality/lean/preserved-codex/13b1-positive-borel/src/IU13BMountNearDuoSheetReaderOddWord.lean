import IU13BMountNearDuoSheetReaderHullLinked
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
namespace Reader
variable {H I Y J W' O E₀ I₀ flag want : M.obj}
open IU13B2.Dyadic
variable {φ ψ : M.obj → Prop} {ℓ : List Formula} {env : Nat → M.obj}

variable {Q₀ X₀ Z₀ : M.obj}

theorem fixed_word (od : M.Ordinal δ)
    (el : Elementary M X Y g) (tx : M.isTrans X) (ty : M.isTrans Y)
    (jump : Jumps M δ X g τ) (tx' : M.mem t X)
    (kw : M.mem k M.omega) (m : M.Map t k M.omega) :
    M.app g t = t := by
  obtain ⟨wt,td,ts,_,fix⟩ := jump
  have tr := od.2.1 _ td
  have low := tr _ wt _ kw
  have wx := tx _ ts _ wt
  have r := image_map el tx ty (tx _ wx _ kw) wx tx' m
  rw [fix _ low,fix _ wt] at r
  apply M.map_ext r m
  intro i ik
  have p := el.atPair tx ty tx' (m.2 _ ik).2
  rw [fix _ (tr _ low _ ik),fix _ (tr _ wt _ (m.2 _ ik).1)] at p
  exact map_at r p

theorem next_word (pred : Loom.GStarPred M n k s t) (m : M.Map s n M.omega) :
    M.sub t s ∧ ¬M.sub s t := by
  obtain ⟨kw,rfl,tm,e⟩ := pred
  constructor
  · intro x xt
    obtain ⟨i,ik,rfl⟩ := tm.1 _ xt
    rw [e _ ik]
    exact (m.2 _ (below_top ik)).2
  intro h
  have top := (m.2 _ (at_top _ _)).2
  exact not_self M k (pair_domain tm (show M.atPair t k _ from h _ top)).1
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

