import RiseSuccessorTest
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

variable {W₀ W₁ W₂ W₃ W₄ W₅ W₆ W₇ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ : V.obj}

variable {V₁ V₂ D₂ α₁ α₂ σ₀ σ₁ : V.obj}

open BinaryNames
variable {W' : ZFCModel.{0}} {F' : W'.obj} {e : Inclusion V W'}

variable {K' E' : ZFCModel.{0}} {ι' : Inclusion V K'} {ν' : Inclusion V E'} {j' : Inclusion K' E'}

variable {A' : Stock V} {B' : V.Map f (C V) (C V)}


def CompatibleCuts (V : ZFCModel.{0}) (P L p q : V.obj) :=
  ∀ a, support V p a → ∀ d, Bank13B2.Prefix V p (V.succ a) d →
    ∀ z, V.mem z P → V.atPair L z q → Bank13B2.common V P L z d

def BelowSlot (V : ZFCModel.{0}) (D a t v p : V.obj) :=
  ∀ w, V.atPair p a w → v = w ∨ Construction.Row V D a t (V.ordered v w)

def Both (V : ZFCModel.{0}) (T D a p q t v : V.obj) :=
  Construction.Row V T a t v ∧ BelowSlot V D a t v p ∧ BelowSlot V D a t v q

def Choices (V : ZFCModel.{0}) (T : V.obj) := V.sUnion (V.sUnion (V.sUnion (V.sUnion T)))

theorem choice_bound (h : Construction.Row V T a t v) : V.mem v (Choices V T) :=
  second_bound (second_bound h)

theorem projected (it : Iteration V P L T D₀)
    (p₀ : V.mem p P) (q₀ : V.mem q P) (u : CompatibleCuts V P L p q)
    (i : V.mem a V.omegaTwo) (m : support V p a ∨ support V q a)
    (z₀ : V.mem z P) (l : V.atPair L z q) :
    ∃ r v, V.mem r P ∧ V.atPair L r z ∧ V.atPair r a v ∧
      ∀ t, Bank13B2.Prefix V r a t → Both V T D₀ a p q t v := by
  by_cases h : support V p a
  · obtain ⟨d,pr⟩ := prefix_exists V p (V.succ a)
    have d₀ := prefix_condition it p₀ (ord_mem V.laws.omegaTwo_spec.1.1 (next_coord i)) pr
    have lift (w) (e : V.atPair p a w) := (restrict_pair pr _ _).mpr ⟨e,end_mem V a⟩
    obtain ⟨r,k,b,c⟩ := u a h d pr z z₀ l
    obtain ⟨w,s⟩ := h
    obtain ⟨v,x,_⟩ := (it.order _ _ k d₀).mp c _ _ (lift _ s)
    exact ⟨_,_,k,b,x,fun _ t => ⟨last_row it k t x,
      fun _ e => last_edge it d₀ k c t (lift _ e) x,
      fun _ e => last_edge it q₀ k (it.transitive _ _ _ k z₀ q₀ b l) t e x⟩⟩
  obtain ⟨w,s⟩ := m.resolve_left h
  obtain ⟨v,x,_⟩ := (it.order _ _ z₀ q₀).mp l _ _ s
  exact ⟨_,_,z₀,it.orderOn.1 _ z₀,x,fun _ t => ⟨last_row it z₀ t x,
    fun _ e => False.elim (h ⟨_,e⟩),fun _ e => last_edge it q₀ z₀ l t e x⟩⟩

end IU13B2.Dyadic.InternalTree.Rise
