import B2RetainedMinimum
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

open RankSets
variable {π₀ Q₀ Y₀' T₀ : N₀.obj}

theorem copySink.blocks (s : copySink V L I J π Q B i c)
    (orig : OriginalTreeDiagram V L I J F)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k)
    (jb : V.mem j B) (jw : V.mem j V.omega) (ij : V.atPair I i j)
    (ff : StageArrow V J i j f) (u : Elementary V (V.app L j) Q b) :
    ¬∀ x, V.mem x (V.app L i) → V.app b (V.app f x) = V.app c x := by
  intro eq
  have p := actual_copy_next orig tr s.1 jw ij ff u eq
  have m := (orig.admissible _ _ _ s.1.1 jw (.inr ij) ff).1
  apply s.2 _ _ jb p
  refine ⟨i,c,j,b,f,rfl,rfl,ij,ff,?_⟩
  intro x y z h w
  obtain ⟨_,k,r⟩ := s.1.2.2.1.1.1 _ h
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) r
  obtain ⟨_,_,e⟩ := m.1 _ w
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  rw [←eq _ k]
  exact (u.1.2 _ (m.2 _ k).1).2

theorem lifted_trans (ι : Inclusion V N₀)
    (tr : ∀ i j k, V.atPair I i j → V.atPair I j k → V.atPair I i k) :
    ∀ i j k, N₀.atPair (ι.j I) i j → N₀.atPair (ι.j I) j k → N₀.atPair (ι.j I) i k := by
  intro i j k v w
  obtain ⟨x,y,rfl,rfl,h⟩ := actual_inclusion_graph_entry ι v
  obtain ⟨u,z,r,rfl,p⟩ := actual_inclusion_graph_entry ι w
  obtain rfl := ι.inj _ _ r
  exact (ι.graph _ _ _).mpr (tr _ _ _ h p)

def noSquare (ι : Inclusion V N₀) (A T f : V.obj) (Q c : N₀.obj) :=
  ¬∃ b, Elementary N₀ (ι.j T) Q b ∧
    ∀ x, V.mem x A → N₀.app b (ι.j (V.app f x)) = N₀.app c (ι.j x)

theorem noSquare.no_reading (s : noSquare ι A T f Q₀ s₀)
    (ta : V.isTrans A) (tt : V.isTrans T) (m : V.Map f A T)
    (p : N₀.Map s₀ (ι.j A) Q₀) :
    ¬ NominalOldStep ι A T f Q₀ s₀ := by
  intro u
  obtain ⟨b,r,h⟩ := actual_aligned_anchor ι ta tt m p u
  apply s
  refine ⟨b,r,?_⟩
  intro x v
  rw [←lift_app ι m v]
  exact h _ ((ι.mem _ _).mpr v)


end IU13B2.Dyadic.InternalTree.Loom
