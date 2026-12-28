import RiseCommute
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

theorem embed_extension (M : Presentation O) (g : Generic O G) (w : Visible e F' G) :
    ∃ j : Inclusion (extension M g) W',
      (∀ x, j.j (g.name x) = interpret W' F' (e.j x)) ∧
      (∀ x, j.j ((checkInclusion M g).j x) = e.j x) ∧ j.j (filterObj M g) = F' := by
  let E := extension M g
  let fn := fun x => interpret W' F' (e.j x)
  let u : E.obj → W'.obj := Quotient.lift (s := g.rel) fn
    (fun x y k => (faithful M g w x y).mpr (g.name_eq.mpr k))
  have inj : ∀ x y, u x = u y → x = y := by
    intro x y
    obtain ⟨a,rfl⟩ := as_name g x
    obtain ⟨b,rfl⟩ := as_name g y
    exact (faithful M g w a b).mp
  have mem : ∀ x y, W'.mem y (u x) ↔ ∃ z, E.mem z x ∧ u z = y := by
    intro x y
    obtain ⟨a,rfl⟩ := as_name g x
    apply (visible_members w a y).trans
    constructor
    · rintro ⟨b,⟨p,m,k⟩,rfl⟩
      exact ⟨g.name b,(g.members _ _).mpr ⟨_,p,m,k,rfl⟩,rfl⟩
    rintro ⟨z,t,rfl⟩
    obtain ⟨b,p,m,k,rfl⟩ := (g.members _ _).mp t
    exact ⟨b,⟨p,m,k⟩,rfl⟩
  let j : Inclusion E W' := ⟨u,inj,mem⟩
  have old (x) : j.j (IU11121.Extension.check M g x) = e.j x := by
    obtain ⟨a,k⟩ := labels_total V M.carrier x
    rw [check_eq M g k]
    exact checked_image M g w k
  refine ⟨j,fun _ => rfl,old,?_⟩
  apply W'.laws.ext
  intro z
  apply (j.members (filterObj M g) z).trans
  apply Iff.trans _ (w z).symm
  constructor
  · rintro ⟨a,b,rfl⟩
    obtain ⟨p,m,rfl⟩ := (filter_mem M g _).mp b
    exact ⟨p,m,(old _).symm⟩
  rintro ⟨p,m,rfl⟩
  exact ⟨_,(filter_mem M g _).mpr ⟨p,m,rfl⟩,old p⟩

end IU13B2.Dyadic.InternalTree.Rise
