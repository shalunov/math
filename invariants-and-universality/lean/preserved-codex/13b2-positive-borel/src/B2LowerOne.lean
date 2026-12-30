import B2LeastDiagram
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}
variable {𝒥₀ : V.obj → Prop} {C₀ O₀ S₀ E₀ W₀ G₀ q₀ g₀ a₄ a₅ a₆ : V.obj}

variable {h k₀ t₄ η₁ η₂ t₅ G₁ : V.obj} {u' v' α' y' : N₀.obj}

theorem heightDiagram.lower (h : heightDiagram V γ T x y A θ f)
    (p : V.mem w A) (b : V.mem β (V.app f w))
    (small : ∀ v, linkedAt V V.omega γ T x y w v → V.mem (V.app f v) β) : False := by
  obtain ⟨R,r⟩ := V.relate A θ (push w (push β (V.env f)))
    (fun s => (s 0 = s 2 ∧ s 1 = s 3) ∨ (s 0 ≠ s 2 ∧ V.atPair (s 4) (s 0) (s 1)))
    (by sets16410)
  change V.Rel A θ R (fun i y => (i = w ∧ y = β) ∨ (i ≠ w ∧ V.atPair f i y)) at r
  obtain ⟨g,m,c⟩ := select r (by
    intro i a
    by_cases t : i = w
    · exact ⟨_,h.ord.1 _ (h.graph.2 _ p).1 _ b,.inl ⟨t,rfl⟩⟩
    exact ⟨_,(h.graph.2 _ a).1,.inr ⟨t,(h.graph.2 _ a).2⟩⟩)
  have atw : V.app g w = β := (c w p).elim And.right (fun k => (k.1 rfl).elim)
  have eq i (a : V.mem i A) (t : i ≠ w) : V.app g i = V.app f i :=
    (c i a).elim (fun e => (t e.1).elim) (fun e => (map_at h.graph e.2).symm)
  apply (h.reads _ p).2 β b
  refine ⟨g,A,θ,h.ord,m,atw ▸ (m.2 _ p).2,?_⟩
  intro u v e
  obtain ⟨i,j⟩ := h.bound _ _ e
  refine ⟨_,_,(m.2 _ i).2,(m.2 _ j).2,?_⟩
  by_cases a : u = w
  · subst u
    have ne : v ≠ w := by
      rintro rfl
      exact not_self (h.strict e)
    rw [eq _ j ne,atw]
    exact small _ e
  rw [eq _ i a]
  by_cases t : v = w
  · subst v
    rw [atw]
    exact h.ord.2.1 _ (h.graph.2 _ i).1 _ (h.strict e) _ b
  rw [eq _ j t]
  exact h.strict e

theorem heightDiagram.cofinal (h : heightDiagram V γ T x y A θ f)
    (p : V.mem w A) (b : V.mem β (V.app f w)) :
    ∃ v, linkedAt V V.omega γ T x y w v ∧ ¬ V.mem (V.app f v) β := by
  by_contra n
  exact h.lower p b (fun v t => Classical.byContradiction fun u => n ⟨v,t,u⟩)


end IU13B2.Dyadic.InternalTree.Loom
