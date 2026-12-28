import RiseGuardBits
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

def Doubles (V : ZFCModel.{0}) (f g p q : V.obj) :=
  ∃ n, V.atPair f n p ∧ V.atPair g n q

def MatchAt (V : ZFCModel.{0}) (θ : Formula) (P L Γ f g a : V.obj) :=
  ∀ p q, Doubles V f g p q → V.mem p P → V.mem q P →
    (early V p a → early V q a) ∧ (support V q a → support V p a) ∧
    ∀ x y, V.atPair p a x → V.atPair q a y →
      ∀ t u i, Doubles V f g t u → V.mem i V.omega →
        (Yes V θ Γ a x i t → Yes V θ Γ a y i u) ∧
          (No V θ P L Γ a x i t → No V θ P L Γ a y i u)

def Mirrors (V : ZFCModel.{0}) (θ : Formula) (P L Γ A B f g β : V.obj) :=
  (∀ p, V.mem p A → V.mem p P → ∃ q, Doubles V f g p q ∧ V.mem q P) ∧
  (∀ a, V.mem a β → V.mem a B → V.mem a A ∧ MatchAt V θ P L Γ f g a)

def FixedThrough (V : ZFCModel.{0}) (P L D f g r a : V.obj) :=
  ∀ p q s, Doubles V f g p q → V.mem p P → V.mem q P → V.mem s P →
    V.atPair L s r → V.atPair L s p →
    ∀ x v, V.mem x a → V.atPair q x v → ∃ w, V.atPair s x w ∧ extendsAt V D s x w v

theorem master_decision (it : Iteration V P L T D₀) (m : Reading.Master V P L A r)
    (l : Lifts V P L A) (a₀ : V.mem a V.omegaTwo) (k : Cut V P a Q)
    (d : V.mem D A) (u : DenseOn V Q L D)
    (r₀ : Bank13B2.Prefix V r a b) (p₀ : V.mem p Q) (pb : V.atPair L p b) :
    ∃ t s, V.mem t A ∧ V.mem t D ∧ V.mem s P ∧ V.atPair L s r ∧ V.atPair L s p ∧ V.atPair L s t := by
  obtain ⟨B,y,w,v⟩ := demand_at it (.inl a₀) k l d u
  obtain ⟨q,z,qr,qp⟩ := past it m.1 a₀ k r₀ p₀ pb
  obtain ⟨x,x₀,x₁,s,h,sq,sx⟩ := m.2 _ y w _ z qr
  obtain ⟨t,i,j,xt⟩ := v _ x₁ x₀
  exact ⟨_,_,j,i,h,it.transitive _ _ _ h z m.1 sq qr,
    it.transitive _ _ _ h z ((k _).mp p₀).1 sq qp,
    it.transitive _ _ _ h (w.1 _ x₁) ((k _).mp (u.1 _ i)).1 sx xt⟩

theorem fixed_cut (it : Iteration V P L T D₀) (x : FixedThrough V P L D₀ f g r a)
    (h : Doubles V f g p q) (i : V.mem p P) (j : V.mem q P)
    (z : V.mem s P) (sr : V.atPair L s r) (sp : V.atPair L s p)
    (u : early V q a) : V.atPair L s q :=
  (it.order _ _ z j).mpr (fun _ _ t => x _ _ _ h i j z sr sp _ _ (u _ ⟨_,t⟩) t)

end IU13B2.Dyadic.InternalTree.Rise
