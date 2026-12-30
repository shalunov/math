import IU13BMountNearDuoSheetReaderHullFrame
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
variable (c₁ : Counted M X A B f)
include c₁

theorem Counted.inverse (pa : M.mem P A) :
    ∃ j, Elementary M (M.app f P) P j ∧
      (∀ x, M.mem x A → M.mem x P → M.app j (M.app f x) = x) ∧
      ∀ x, M.mem x (M.app f P) → M.mem (M.app j x) A ∧ M.app f (M.app j x) = x := by
  obtain ⟨H,h⟩ := M.cut A (M.env P) (fun s => M.mem (s 0) (s 1)) (by sets16410)
  change SectionTest M A P H at h
  obtain ⟨J,r⟩ := M.relate (M.app f P) P (push A (M.env f))
    (fun s => M.mem (s 1) (s 2) ∧ M.atPair (s 3) (s 1) (s 0)) (by sets16410)
  change M.Rel (M.app f P) P J (fun x y => M.mem y A ∧ M.atPair f y x) at r
  obtain ⟨m,b⟩ := r.map (by
    intro x xp
    obtain ⟨y,ya,yp,rfl⟩ := (c₁.cut.graph.image pa).mp xp
    refine ⟨y,yp,⟨ya,(c₁.cut.maps.1.2 _ ya).2⟩,?_⟩
    exact fun _ _ g => c₁.cut.injective _ _ g.1 ya (map_at c₁.cut.maps.1 g.2))
  have rev x (xp : M.mem x (M.app f P)) := map_at c₁.cut.maps.1 (b _ xp).2
  have inv x (xa : M.mem x A) (xp : M.mem x P) : M.app J (M.app f x) = x :=
    c₁.cut.injective _ _ (b _ ((c₁.mem xa pa).mpr xp)).1 xa (rev _ ((c₁.mem xa pa).mpr xp))
  refine ⟨J,elementary_from_witnesses m ?_ ?_ ?_ (c₁.witness _ _ pa h),inv,
    fun _ x => ⟨(b _ x).1,rev _ x⟩⟩
  · intro x y xp yp e
    exact (rev _ xp).symm.trans ((congrArg (M.app f) e).trans (rev _ yp))
  · intro x y xp yp
    have q := c₁.mem (b _ xp).1 (b _ yp).1
    rwa [rev _ xp,rev _ yp,Iff.comm] at q
  intro x
  rw [h]
  constructor
  · exact fun ⟨xa,xp⟩ => ⟨_,(c₁.mem xa pa).mpr xp,inv _ xa xp⟩
  rintro ⟨_,xp,rfl⟩
  exact ⟨(b _ xp).1,(m.2 _ xp).1⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

