import B2SectionMount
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

def copySink (V : ZFCModel.{0}) (L I J π Q B i c : V.obj) :=
  CopyPosition V L I J π Q i c ∧
  ∀ j b, V.mem j B → CopyPosition V L I J π Q j b →
    ¬ CopyMove V I J (V.ordered i c) (V.ordered j b)

theorem CopyPositionRank.lowest (r : CopyPositionRank V L I J π Q)
    (s : CopyPosition V L I J π Q V.empty π) (z : V.mem V.empty B) :
    ∃ i c, V.mem i B ∧ copySink V L I J π Q B i c := by
  obtain ⟨D,θ,f,h,_,m,d⟩ := r
  obtain ⟨A,t⟩ := V.cut θ (push B (push D (V.env f)))
    (fun s => ∃ i c u, V.mem i (s 1) ∧ V.mem u (s 2) ∧
      u = V.ordered i c ∧ V.atPair (s 3) u (s 0)) (by sets16410)
  change ∀ x, V.mem x A ↔ V.mem x θ ∧ ∃ i c u, V.mem i B ∧ V.mem u D ∧
      u = V.ordered i c ∧ V.atPair f u x at t
  have add i c (p : V.mem i B) (b : CopyPosition V L I J π Q i c) :
      V.mem (V.app f (V.ordered i c)) A := by
    have a := (h (V.ordered i c)).mpr ⟨i,c,rfl,b⟩
    exact (t _).mpr ⟨(m.2 _ a).1,i,c,_,p,a,rfl,(m.2 _ a).2⟩
  obtain ⟨x,a,l⟩ := V.laws.foundation _ (nonempty_set (add _ _ z s))
  obtain ⟨_,i,c,_,p,b,rfl,e⟩ := (t _).mp a
  obtain ⟨_,_,u⟩ := m.1 _ e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) u
  obtain ⟨_,_,eq,pos⟩ := (h _).mp b
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
  refine ⟨_,_,p,pos,?_⟩
  intro j y v w k
  exact l _ (d _ _ b ((h _).mpr ⟨j,y,rfl,w⟩) k) (add _ _ v w)


end IU13B2.Dyadic.InternalTree.Loom
