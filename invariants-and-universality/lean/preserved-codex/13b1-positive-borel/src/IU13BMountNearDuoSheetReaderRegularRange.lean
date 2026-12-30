import IU13BMountNearDuoSheetReaderDirectWalk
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
variable {Λ Ψ Δ Ξ Φ Φ' Ω' Υ P₀ Q X₀ Y₀ A₀ B₀ Q₀ W₁ R₀ U₀ V₀ Y' : M.obj}


variable {π : M.obj}
open Rule5.Scope

def Rising (M : ZFCModel.{0}) (δ x k f : M.obj) :=
  M.Map f x k ∧ (∀ i, M.mem i x → M.Cofinality (M.app f i) (M.app f i) ∧ M.mem δ (M.app f i)) ∧
    ∀ i j, M.mem i x → M.mem j x → M.mem i j → M.mem (M.app f i) (M.app f j)

def Ceiling (M : ZFCModel.{0}) (δ x k : M.obj) :=
  M.Cofinality k k ∧ M.mem δ k ∧ ∃ f, Rising M δ x k f

def InitialHeight (M : ZFCModel.{0}) (δ x k : M.obj) :=
  Ceiling M δ x k ∧ ∀ y, M.mem y k → ¬ Ceiling M δ x y

theorem Rising.restrict (o : M.Ordinal x) (s : Rising M δ x k f) (ix : M.mem i x) :
    Ceiling M δ i (M.app f i) := by
  obtain ⟨g,m,sub⟩ := IU13B.ModelBT.Wadge.restrict_map s.1 (c := i) (o.1 _ ix)
  have ev a (ai : M.mem a i) := map_at s.1 (sub _ (m.2 _ ai).2)
  have r := s.2.1 i ix
  refine ⟨r.1,r.2,g,⟨m.1,?_⟩,?_,?_⟩
  · intro a ai
    refine ⟨?_,(m.2 _ ai).2⟩
    rw [←ev a ai]
    exact s.2.2 _ _ (o.1 _ ix _ ai) ix ai
  · intro a ai
    rw [←ev a ai]
    exact s.2.1 _ (o.1 _ ix _ ai)
  intro a b ai bi ab
  rw [←ev a ai,←ev b bi]
  exact s.2.2 _ _ (o.1 _ ix _ ai) (o.1 _ ix _ bi) ab

theorem InitialHeight.strict (ox : M.Ordinal x) (ix : M.mem i x)
    (a : InitialHeight M δ i u) (b : InitialHeight M δ x v) : M.mem u v := by
  obtain ⟨f,h⟩ := b.1.2.2
  have c := h.restrict ox ix
  rcases ord_compare c.1.1.1 a.1.1.1.1 with sub|small
  · rcases ord_compare a.1.1.1.1 c.1.1.1 with rev|lt
    · have eq := M.laws.ext _ _ fun _ => ⟨sub _,rev _⟩
      rw [eq]
      exact (h.1.2 _ ix).1
    exact b.1.1.1.1.1 _ (h.1.2 _ ix).1 _ lt
  exact (a.2 _ small c).elim

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
