import RiseInterpretLift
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


theorem up_object {O' : IU11121.Forcing.Order V.toSets}
    (N : Presentation O') (h : Generic O' G) (P L : V.obj) :
    let E := extension N h
    let j := checkInclusion N h
    ∃ B, ∀ x, E.mem x B ↔ E.mem x (j.j P) ∧ ∃ y, E.mem y (filterObj N h) ∧ E.atPair (j.j L) y x := by
  intro E j
  exact E.cut (j.j P) (push (filterObj N h) (E.env (j.j L)))
    (fun s => ∃ y, E.mem y (s 1) ∧ E.atPair (s 2) y (s 0)) (by int16410)

def SameExtension {O' : IU11121.Forcing.Order V.toSets} {G' : Set V.obj}
    (N : Presentation O') (h : Generic O' G') (M : Presentation O) (g : Generic O G) :=
  let K := extension N h
  let E := extension M g
  let u := checkInclusion N h
  let v := checkInclusion M g
  ∃ j : Inclusion K E, Function.Surjective j.j ∧
    (∀ t, j.j (u.j t) = v.j t) ∧
    (∀ x, j.j (h.name x) = interpret E (j.j (filterObj N h)) (v.j x)) ∧
    ∃ F, j.j F = filterObj M g ∧ ∀ x, j.j (interpret K F (u.j x)) = g.name x

theorem same_extension (o : OrderOn V P L) (d : DenseOn V P L X)
    (M : Presentation (internalOrder o)) (g : Generic (internalOrder o) G)
    (N : Presentation (internalOrder (restricted_order o d)))
    (h : Generic (internalOrder (restricted_order o d)) (segment V G X)) : SameExtension N h M g := by
  let E := extension M g
  let K := extension N h
  let u := checkInclusion N h
  let v := checkInclusion M g
  obtain ⟨j,t,k,r⟩ := segment_inclusion M g N h
  obtain ⟨B,b⟩ := up_object N h P L
  have eq : j.j B = filterObj M g := by
    apply E.laws.ext
    intro y
    rw [j.members]
    constructor
    · rintro ⟨x,i,rfl⟩
      obtain ⟨m,z,l,w⟩ := (b _).mp i
      obtain ⟨p,p₀,rfl⟩ := (u.members _ _).mp m
      obtain ⟨q,q₀,rfl⟩ := (filter_mem N h _).mp l
      exact (filter_mem M g _).mpr ⟨p,g.weaker _ q₀.1 _ ⟨g.valid _ q₀.1,p₀,
        (u.graph _ _ _).mp w⟩,(t p).symm⟩
    intro b'
    obtain ⟨p,i,rfl⟩ := (filter_mem M g _).mp b'
    obtain ⟨x,m,l⟩ := dense_below o d g i
    exact ⟨_,(b _).mpr ⟨(u.mem _ _).mpr (g.valid _ i),_,
      (filter_mem N h _).mpr ⟨x,m,rfl⟩,(u.graph _ _ _).mpr l⟩,t p⟩
  have l (x) : j.j (interpret K B (u.j x)) = g.name x := by
    rw [interpret_lift,eq,t]
    exact interpret_name M g x
  refine ⟨j,?_,t,r,B,eq,l⟩
  intro y
  obtain ⟨x,rfl⟩ := as_name g y
  exact ⟨_,l x⟩

end IU13B2.Dyadic.InternalTree.Rise
