import IU13BMountNearDuoSheetReaderStrong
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
variable {τ₀ w₀ models labels N : M.obj} {r₂ r₃ : Loom.GStarRound M}
variable {charts models' labels' charts' : M.obj}
variable {left right : M.obj}

def Family (M : ZFCModel.{0}) (L O J i T : M.obj) :=
  ∀ j f, M.atPair T j f → M.mem j M.omega ∧ M.Map f (M.app L i) (M.app L j) ∧
    ((j = i ∧ ∀ x, M.mem x (M.app L i) → M.app f x = x) ∨
      (j ≠ i ∧ j ≠ M.empty ∧ ∃ g, M.atPair T (M.app O j) g ∧
        ∀ x, M.mem x (M.app L i) → M.app f x = M.app (M.app J j) (M.app g x)))

def Line (M : ZFCModel.{0}) (L O J i j f : M.obj) :=
  M.mem i M.omega ∧ ∃ T, Family M L O J i T ∧ M.atPair T j f

theorem Line.map (r : Line M L O J i j f) : M.Map f (M.app L i) (M.app L j) := by
  obtain ⟨_,_,h,a⟩ := r
  exact (h _ _ a).2.1

theorem Line.target (r : Line M L O J i j f) : M.mem j M.omega := by
  obtain ⟨_,_,h,a⟩ := r
  exact (h _ _ a).1

theorem Line.view (r : Line M L O J i j f) :
    (j = i ∧ Ident M (M.app L i) f) ∨
    (j ≠ i ∧ j ≠ M.empty ∧ ∃ g, Line M L O J i (M.app O j) g ∧
      ∀ x, M.mem x (M.app L i) → M.app f x = M.app (M.app J j) (M.app g x)) := by
  obtain ⟨iw,T,h,a⟩ := r
  obtain ⟨_,m,⟨rfl,b⟩|⟨ne,nz,g,e,eq⟩⟩ := h _ _ a
  · exact .inl ⟨rfl,m,b⟩
  exact .inr ⟨ne,nz,g,⟨iw,T,h,e⟩,eq⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

