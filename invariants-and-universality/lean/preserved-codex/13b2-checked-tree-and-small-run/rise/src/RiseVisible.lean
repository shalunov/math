import RiseInterpret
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

def Visible (e : Inclusion V W') (F' : W'.obj) (G : Set V.obj) :=
  ∀ p, W'.mem p F' ↔ ∃ q ∈ G, e.j q = p

theorem trans_image (e : Inclusion V W') (t : V.isTrans T) : W'.isTrans (e.j T) := by
  intro x h y k
  obtain ⟨z,a,rfl⟩ := (e.members _ _).mp h
  obtain ⟨w,b,rfl⟩ := (e.members _ _).mp k
  exact (e.mem _ _).mpr (t _ a _ b)

theorem live_image (w : Visible e F' G) (x : V.obj) (y : W'.obj) :
    Read.Live W' F' (e.j x) y ↔ ∃ z, (∃ p ∈ G, V.atPair x z p) ∧ e.j z = y := by
  constructor
  · rintro ⟨p,m,a⟩
    obtain ⟨T,t,n⟩ := ground_transitive_cover V x
    obtain ⟨z,_,rfl⟩ := (e.members _ _).mp (Read.stays (trans_image e t) ((e.mem _ _).mpr n) ⟨p,m,a⟩)
    obtain ⟨q,h,rfl⟩ := (w _).mp m
    exact ⟨z,⟨_,h,(e.graph _ _ _).mp a⟩,rfl⟩
  rintro ⟨z,⟨p,h,a⟩,rfl⟩
  exact ⟨_,(w _).mpr ⟨_,h,rfl⟩,(e.graph _ _ _).mpr a⟩

theorem visible_members (w : Visible e F' G) (x : V.obj) (y : W'.obj) :
    W'.mem y (interpret W' F' (e.j x)) ↔
    ∃ z, (∃ p ∈ G, V.atPair x z p) ∧ interpret W' F' (e.j z) = y := by
  rw [interpret_iff]
  constructor
  · rintro ⟨_,h,rfl⟩
    obtain ⟨_,a,rfl⟩ := (live_image w _ _).mp h
    exact ⟨_,a,rfl⟩
  rintro ⟨_,a,rfl⟩
  exact ⟨_,(live_image w _ _).mpr ⟨_,a,rfl⟩,rfl⟩

end IU13B2.Dyadic.InternalTree.Rise
