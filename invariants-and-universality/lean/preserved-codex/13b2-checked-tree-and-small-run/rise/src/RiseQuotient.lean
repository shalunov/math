import RiseVisible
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

theorem quotient_graph (M : Presentation O) (g : Generic O G) (w : Visible e F' G) (T : V.obj) :
    ∃ R, ∀ x y, V.mem x T → V.mem y T → (W'.atPair R (e.j x) (e.j y) ↔ g.name x = g.name y) := by
  obtain ⟨U,u⟩ := V.cartesian T T
  obtain ⟨S,s⟩ := V.relate U M.carrier (V.env M.edges) (fun t =>
    ∃ a b, t 0 = V.ordered a b ∧ Bisim V (t 2) (t 1) a b)
    (by apply ZFCModel.D.some; apply ZFCModel.D.some; apply ZFCModel.D.both
        · apply ZFCModel.D.orderedEq
        apply dBisim)
  obtain ⟨R,r⟩ := W'.cut (e.j U) (push F' (W'.env (e.j S)))
    (fun t => ∃ p, W'.mem p (t 1) ∧ W'.atPair (t 2) (t 0) p) (by int16410)
  refine ⟨R,?_⟩
  intro x y i j
  have a := (product_entry u _ _).mpr ⟨i,j⟩
  unfold Sets.atPair
  rw [←e.ordered,r,g.name_eq]
  constructor
  · rintro ⟨_,p,h,k⟩
    obtain ⟨q,m,rfl⟩ := (w _).mp h
    obtain ⟨_,_,z,v⟩ := (s.2 _ _ a ((M.valid _).mpr (g.valid _ m))).mp ((e.graph _ _ _).mp k)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) z
    exact ⟨_,m,(match_iff M (g.valid _ m)).mp v⟩
  rintro ⟨p,m,k⟩
  exact ⟨(e.mem _ _).mpr a,_,(w _).mpr ⟨_,m,rfl⟩,
    (e.graph _ _ _).mpr ((s.2 _ _ a ((M.valid _).mpr (g.valid _ m))).mpr
      ⟨_,_,rfl,(match_iff M (g.valid _ m)).mpr k⟩)⟩

end IU13B2.Dyadic.InternalTree.Rise
