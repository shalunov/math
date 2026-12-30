import IU13BMountNearDuoSheetReaderHullInput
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

def ShiftIndex (M : ZFCModel.{0}) (F δ K : M.obj) :=
  M.Rel F δ K (fun g x =>
    (∃ y, M.atPair g x y ∧ M.mem x y) ∧ ∀ z, M.mem z x → M.atPair g z z)

theorem shift_index (M : ZFCModel.{0}) (F δ : M.obj) : ∃ K, ShiftIndex M F δ K := by
  obtain ⟨K,h⟩ := M.relate F δ (M.env M.empty)
    (fun s => (∃ y, M.atPair (s 0) (s 1) y ∧ M.mem (s 1) y) ∧
      ∀ z, M.mem z (s 1) → M.atPair (s 0) z z) (by sets16410)
  exact ⟨K,h⟩

variable (c₁ : Counted M X A B f)
include c₁
theorem Counted.mark (ka : M.mem K A) (ga : M.mem g A)
    (index : ShiftIndex M F δ K) (od : M.Ordinal δ) (gf : M.mem g F)
    (m : M.Map g P Y) (tr : M.isTrans P) (xp : M.mem x P) (xd : M.mem x δ)
    (jump : M.mem x (M.app g x)) (fix : ∀ z, M.mem z x → M.app g z = z) : M.mem x A := by
  have h : M.atPair K g x := (index.2 _ _ gf xd).mpr
    ⟨⟨_,(m.2 _ xp).2,jump⟩,fun z zx => by
      have b := (m.2 _ (tr _ xp _ zx)).2
      rwa [fix _ zx] at b⟩
  obtain ⟨y,ya,p⟩ := c₁.lookup _ _ ka ga ⟨_,h⟩
  have yd : M.mem y δ := by
    obtain ⟨_,_,_,h',z⟩ := index.1 _ p
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) z
    exact h'
  obtain ⟨⟨v,e,yv⟩,below⟩ := (index.2 _ _ gf yd).mp p
  rcases od.2.2 _ _ xd yd with eq|xy|yx
  · rwa [eq]
  · rw [map_at m (below _ xy)] at jump
    exact (not_self M x jump).elim
  have t := (map_at m e).symm.trans (fix _ yx)
  rw [t] at yv
  exact (not_self M y yv).elim
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
