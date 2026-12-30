import IU13BMountNearDuoSheetReaderHullWitness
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

theorem hull_lookup (M : ZFCModel.{0}) :
    HullLaw M (fun A => ∀ g x, M.mem g A → M.mem x A →
      (∃ y, M.atPair g x y) → ∃ y, M.mem y A ∧ M.atPair g x y) := by
  have d : M.D (fun v => M.atPair (v 1) (v 2) (v 0)) := by sets16410
  apply (table_rule (P := fun g x _ _ _ y => M.atPair g x y) d).change
  exact fun _ _ rule _ _ ga xa => rule _ _ _ _ _ ga xa ga ga ga

structure Counted (M : ZFCModel.{0}) (X A B f : M.obj) : Prop where
  cut : IU13B2.Dyadic.Fragment.Collapse M X A B f []
  lookup : ∀ g x, M.mem g A → M.mem x A → (∃ y, M.atPair g x y) →
    ∃ y, M.mem y A ∧ M.atPair g x y
  witness : ∀ P H, M.mem P A → SectionTest M A P H → Witnesses M P H

theorem counted (ok : DefaultEmpty M) (params : List M.obj) :
    ∃ X A B f, Counted M X A B f ∧ ∀ x ∈ params, M.mem x A := by
  obtain ⟨l,g⟩ := (hull_lookup M).combine (hull_witness ok)
  obtain ⟨X,A,B,f,h,_,p⟩ := internal_hull l (refl_bound M M.omega) params
  have law := g A h.honest h.c.hull.digits
  exact ⟨_,_,_,_,⟨h.c,law.1,law.2 h.c.hull.pairs⟩,p⟩

variable (c₁ : Counted M X A B f)
include c₁

theorem Counted.mem (xa : M.mem x A) (ya : M.mem y A) :
    M.mem (M.app f x) (M.app f y) ↔ M.mem x y := by
  rw [c₁.cut.graph.image ya]
  exact ⟨fun ⟨_,za,zy,e⟩ => (c₁.cut.injective _ _ za xa e) ▸ zy,
    fun h => ⟨x,xa,h,rfl⟩⟩

theorem Counted.section_trans (pa : M.mem P A) (tr : M.isTrans P) :
    M.isTrans (M.app f P) := by
  intro x xp y yx
  obtain ⟨x,xa,xi,rfl⟩ := (c₁.cut.graph.image pa).mp xp
  obtain ⟨y,ya,yi,rfl⟩ := (c₁.cut.graph.image xa).mp yx
  exact (c₁.mem ya pa).mpr (tr _ xi _ yi)

theorem Counted.small (pa : M.mem P A) : Count M (M.app f P) :=
  ZFCModel.trans (sub_bound (c₁.cut.transitive _ (c₁.cut.maps.1.2 _ pa).1)) c₁.cut.count
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

