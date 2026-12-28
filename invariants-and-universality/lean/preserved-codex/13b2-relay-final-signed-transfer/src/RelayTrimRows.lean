import RelaySliceFilter
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

theorem trim_rows (h : preparedAt V P L A a Q X b N F) :
    ∃ M, preparedAt V P L A a Q X b M F ∧ boundedRows V Q X M ∧
      ∀ K q, necessary V P L q (agrees V Q M K) → necessary V P L q (agrees V Q N K) := by
  obtain ⟨M,m⟩ := V.relate Q X (V.env N) (fun t => V.atPair (t 2) (t 0) (t 1)) (by int16410)
  have cut (p t) (v : V.atPair M p t) : V.mem p Q ∧ V.mem t X := boundedRows.pair m.1 v
  have left (p t) (v : V.atPair M p t) := (m.2 p t (cut p t v).1 (cut p t v).2).mp v
  have right (p t) (v : V.mem p Q) (w : V.atPair N p t) : V.atPair M p t :=
    (m.2 p t v (h.2.1.pair w).2).mpr w
  refine ⟨M,⟨h.1,?_,h.2.2.1,?_⟩,m.1,?_⟩
  · intro t i
    obtain ⟨p,q,a,b,rfl⟩ := m.1 _ i
    exact ⟨_,_,(h.2.1.pair (left _ _ i)).1,b,rfl⟩
  · intro o G g w
    have k := h.2.2.2 o G g w
    have eq : projectedHit V M G = projectedHit V N G := by
      ext p
      constructor
      · rintro ⟨_,i,j⟩
        exact ⟨_,i,left _ _ j⟩
      rintro ⟨_,i,j⟩
      exact ⟨_,i,right _ _ (k.1.inside _ ⟨_,i,j⟩).2 j⟩
    unfold current followsRow
    rw [eq]
    exact k
  intro K q n o G g w p a
  apply (n _ G g w p a).trans
  exact ⟨fun ⟨_,i,j⟩ => ⟨_,i,left _ _ j⟩,fun ⟨_,i,j⟩ => ⟨_,i,right _ _ a j⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
