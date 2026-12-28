import RiseChart
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}

open Reading
variable {π τ₀ : V.obj} {forms : List Formula}

variable {Γ Γ₀ Γ₁ Ω₀ Ω₁ Φ₀ Φ₁ Δ Ξ : V.obj}

variable {A₁ A₂ F₁ F₂ U₁ U₂ E₁ E₂ T₁ T₂ d₁ d₂ w₁ w₂ : V.obj}

def Yes (V : ZFCModel.{0}) (θ : Formula) (Γ a x i p : V.obj) :=
  ∃ z Q E U F, V.atPair Γ a z ∧ Quad V z Q E U F ∧ Signal V θ Q E U F p x i

def No (V : ZFCModel.{0}) (θ : Formula) (P L Γ a x i p : V.obj) :=
  ∀ q, V.mem q P → early V q a → V.atPair L q p → ¬Yes V θ Γ a x i q

def BitChoice (V : ZFCModel.{0}) (θ : Formula) (P L Γ a x i D : V.obj) :=
  ∀ p, V.mem p D ↔ V.mem p P ∧ early V p a ∧
    (Yes V θ Γ a x i p ∨ No V θ P L Γ a x i p)

theorem yesF (θ : Formula) (Γ a x i p : Nat) :
    Uniform (fun M s => Yes M θ (s Γ) (s a) (s x) (s i) (s p)) := by
  unfold Yes Quad
  repeat first | apply signalF | apply SyntaxAll.entryF | apply pairF | apply con | apply exF

theorem noF (θ : Formula) (P L Γ a x i p : Nat) :
    Uniform (fun M s => No M θ (s P) (s L) (s Γ) (s a) (s x) (s i) (s p)) := by
  unfold No early support
  repeat first | apply yesF | apply SyntaxAll.entryF | apply memF | apply notF | apply toF
               | apply allF | apply exF

theorem dBitChoice (V : ZFCModel.{0}) (θ : Formula) (P L Γ a x i D : Nat) :
    V.D (fun s => BitChoice V θ (s P) (s L) (s Γ) (s a) (s x) (s i) (s D)) := by
  obtain ⟨_,h⟩ := (show Uniform
    (fun M s => BitChoice M θ (s P) (s L) (s Γ) (s a) (s x) (s i) (s D)) by
    unfold BitChoice early support
    repeat first | apply yesF | apply noF | apply SyntaxAll.entryF | apply memF | apply SyntaxAll.cond
                 | apply toF | apply con | apply dis | apply allF | apply exF)
  exact ⟨_,h V⟩

theorem yes_iff (m : V.Map Γ V.omegaTwo B) (a₀ : V.mem a V.omegaTwo)
    (t : Quad V (V.app Γ a) Q E U F) :
    Yes V θ₀ Γ a x i p ↔ Signal V θ₀ Q E U F p x i := by
  refine ⟨?_,fun k => ⟨_,_,_,_,_,(m.2 _ a₀).2,t,k⟩⟩
  rintro ⟨_,_,_,_,_,w,c,d⟩
  rw [←map_at m w] at c
  obtain ⟨rfl,rfl,rfl,rfl⟩ := quad_eq t c
  exact d

theorem yes_mono (c : Charts V θ₀ P L T D₀ Γ) (a₀ : V.mem a V.omegaTwo)
    (p₀ : V.mem p P) (p₁ : early V p a) (q₀ : V.mem q P) (q₁ : early V q a) (qp : V.atPair L q p)
    (t : Yes V θ₀ Γ a x i p) : Yes V θ₀ Γ a x i q := by
  obtain ⟨_,m,h₀⟩ := c
  obtain ⟨_,_,_,_,u,f,k,l,_⟩ := h₀ _ a₀
  obtain ⟨_,M,rfl,rfl⟩ := SyntaxAll.realize l
  exact (yes_iff m a₀ u).mpr (signal_down M
    ((k _ _).mpr ⟨(f _).mpr ⟨q₀,q₁⟩,(f _).mpr ⟨p₀,p₁⟩,qp⟩) ((yes_iff m a₀ u).mp t))

end IU13B2.Dyadic.InternalTree.Rise
