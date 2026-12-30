import B2SectionRise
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

def admitsHeight (V : ZFCModel.{0}) (ω γ T x y w α : V.obj) :=
  ∃ f A θ, V.Ordinal θ ∧ V.Map f A θ ∧ V.atPair f w α ∧
    ∀ u v, linkedAt V ω γ T x y u v →
      ∃ a b, V.atPair f u a ∧ V.atPair f v b ∧ V.mem b a

theorem admitsHeight.ord (h : admitsHeight V ω γ T x y w α) : V.Ordinal α := by
  obtain ⟨_,_,_,a,b,c,_⟩ := h
  exact ord_mem a (pair_domain b c).2

theorem admitsHeight.drop (h : admitsHeight V ω γ T x y w α)
    (l : linkedAt V ω γ T x y w v) :
    ∃ β, V.mem β α ∧ admitsHeight V ω γ T x y v β := by
  obtain ⟨f,A,θ,o,m,e,k⟩ := h
  obtain ⟨_,b,d,t,r⟩ := k _ _ l
  rw [(map_at m d).symm.trans (map_at m e)] at r
  exact ⟨b,r,f,A,θ,o,m,t,k⟩

theorem finiteWord.bound (c : V.Product V.omega γ A) (u : V.mem i V.omega)
    (m : V.Map w i γ) : V.mem w (V.power A) := by
  apply (V.laws.power_spec _ _).mpr
  intro z h
  obtain ⟨n,e,rfl⟩ := m.1 _ h
  exact (product_entry c _ _).mpr ⟨V.omega_ord.1 _ u _ e,(m.2 _ e).1⟩

theorem admitsHeight.obtain (l : levelTree V γ (sectionLevels V T x y))
    (n : ¬ordinalProjection V γ T x y)
    (u : V.mem i V.omega) (m : V.Map w i γ) :
    ∃ α, admitsHeight V V.omega γ T x y w α := by
  obtain ⟨A,c⟩ := V.cartesian V.omega γ
  obtain ⟨R,r⟩ := V.relate (V.power A) (V.power A)
    (push V.omega (push γ (push T (push x (V.env y)))))
    (fun s => linkedAt V (s 2) (s 3) (s 4) (s 5) (s 6) (s 1) (s 0))
    (by unfold linkedAt sectionEntry takeBits; sets16410)
  have h : ¬∃ s, V.Map s V.omega (V.power A) ∧ ∀ j, V.mem j V.omega →
      V.atPair R (V.app s (V.succ j)) (V.app s j) := by
    rintro ⟨s,a,b⟩
    apply n
    apply sectionLevels.passes.mp
    apply strictLink.projection l a
    intro j t
    exact linkedAt.level.mp ((r.2 _ _ (a.2 _ (V.laws.infinity.1.2 _ t)).1 (a.2 _ t).1).mp (b _ t))
  obtain ⟨θ,f,o,fm,t⟩ := ranked_attempt_tree h
  refine ⟨_,f,_,θ,o,fm,(fm.2 _ (finiteWord.bound c u m)).2,?_⟩
  intro v z e
  obtain ⟨_,_,j,k,b,d,_⟩ := show linkedAt V V.omega γ T x y v z from e
  have a := finiteWord.bound c j b
  have g := finiteWord.bound c k d
  exact ⟨_,_,(fm.2 _ a).2,(fm.2 _ g).2,t _ _ g a ((r.2 _ _ g a).mpr e)⟩

end IU13B2.Dyadic.InternalTree.Loom
