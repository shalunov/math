import RiseBorelTrace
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


def OldTrace {K E : ZFCModel.{0}} (j : Inclusion K E) (A : K.obj) (g B : E.obj) :=
  BorelC E B ∧ ∀ x, K.mem x (C K) → ∃ y, K.mem y (C K) ∧ j.j y = E.app g (j.j x) ∧
    (E.mem (j.j x) B ↔ K.atPair A x y)

theorem trace_old (u : Generic (first V) G) (i : Inclusion (Ext u) W')
    (k : ∀ t, i.j (ck u t) = e.j t) {r g H A : W'.obj}
    (d : RealizedSeries W' (i.j (Dyadic.F u)) r g H) (a : ContinuousTests W' A)
    (h : V.Rel (C V) (C V) B (fun x y => W'.atPair A (e.j x) (e.j y))) :
    ∃ Z T, OldTrace e B g Z ∧ W'.Map T W'.omega (W'.power (C W')) ∧
      (∀ j, W'.mem j W'.omega → PartOf W' W'.omega (C W') A H r j (W'.app T j)) ∧
      UnionOf W' T Z := by
  obtain ⟨Z,T,z,m,l,t,o⟩ := borel_trace d a
  have y := lift_map i (f_total u)
  have eq : i.j (ck u (C V)) = e.j (C V) := k _
  rw [eq] at y
  refine ⟨Z,T,⟨z,?_⟩,m,l,t⟩
  intro x p
  obtain ⟨v,b⟩ := y.2 _ ((e.mem _ _).mpr p)
  obtain ⟨w,q,f⟩ := (e.members _ _).mp v
  have b' : W'.atPair (i.j (Dyadic.F u)) (e.j x) (e.j w) := f.symm ▸ b
  exact ⟨_,q,(map_at d.2.1.1 (d.2.2.2 _ _ b').1).symm,
    (o _ _ (old_real e p) b').trans (h.2 _ _ p q).symm⟩

end IU13B2.Dyadic.InternalTree.Rise
