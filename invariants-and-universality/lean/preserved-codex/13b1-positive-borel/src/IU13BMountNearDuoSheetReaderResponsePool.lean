import IU13BMountNearDuoSheetReaderCapturePair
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
open IU11121.Hull

theorem CodeWith.pool {Q : M.obj → M.obj → Prop}
    (p : CodeWith M (fun s => Q (s 1) (s 0))) (T : M.obj) :
    ∃ H, M.sub T H ∧ M.isTrans H ∧
      (∀ a b, M.mem a H → M.mem b H → M.mem (M.ordered a b) H) ∧
      ∀ x, M.mem x H → (∃ y, Q x y) → ∃ y, M.mem y H ∧ Q x y := by
  obtain ⟨φ,r,h⟩ := p.neg.capture₂ (M.env M.empty)
  obtain ⟨A,t,q⟩ := finite_environment M r (M.adjoin T M.empty) (width φ)
  obtain ⟨H,sub,club⟩ := Loom.reflects_pool M (Loom.universalParts (.all φ)) A
  have empty := sub _ (t _ ((M.adjoin_iff _ _ _).mpr (.inr rfl)))
  let a (i : Nat) := if i < width φ then r i else M.empty
  have inside (i : Nat) : M.mem (a i) H := by
    unfold a
    split
    · exact sub _ (q _ ‹_›)
    exact empty
  have same : Agree (width φ) a r := fun _ l => ite_eq_left l
  have law (x y) : φ.holds M.mem (push y (push x a)) ↔ ¬Q x y :=
    (IU11121.Hull.finite M.toSets φ _ _ (extend (extend same x) y)).trans (h x y)
  refine ⟨H,fun _ z => sub _ (t _ ((M.adjoin_iff _ _ _).mpr (.inl z))),
    club.1,club.2.1,?_⟩
  rintro x hx ⟨y,b⟩
  by_contra no
  have inside' (i) : M.mem (push x a i) H := by
    cases i with
    | zero => exact hx
    | succ i => exact inside i
  apply (law x y).mp _ b
  refine (club.agree (.all φ) (fun _ z => z) _ inside').mp ?_ y
  intro z hz
  apply (club.agree φ (fun _ u => List.mem_cons_of_mem _ u) (push z (push x a)) ?_).mpr
  · exact (law x z).mpr fun hit => no ⟨z,hz,hit⟩
  rintro (_|i)
  · exact hz
  exact inside' i
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
