import RiseMany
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


theorem first_bound (s : V.sub S V.omegaOne) (c : Count V S) :
    ∃ a, V.mem a V.omegaOne ∧ V.sub S a := by
  obtain ⟨R,w⟩ := V.relate S V.omegaOne (V.env S) (fun x => V.mem (x 1) (x 0)) (by int16410)
  change V.Rel S V.omegaOne R (fun x y => V.mem y x) at w
  have o := V.laws.omegaOne_spec.1.1
  by_cases k : ∀ y, V.mem y V.omegaOne → ∃ x, V.mem x S ∧ V.mem y x
  · exfalso
    apply smaller V.laws.omegaOne_spec.1 V.laws.omegaOne_spec.2.1
    apply cover_bound (r := R) (omegaInf V) c
    · intro y m
      obtain ⟨x,i,l⟩ := k _ m
      exact ⟨_,i,(w.2 _ _ i m).mpr l⟩
    intro x i B e
    exact trans (sub_bound (fun _ l => (w.2 _ _ i ((e _).mp l).1).mp ((e _).mp l).2))
      (below_one (s _ i))
  push Not at k
  obtain ⟨y,j,f⟩ := k
  obtain ⟨a,u,v⟩ := ZFCModel.larger (one_inf V) j
  refine ⟨a,u,?_⟩
  intro x i
  rcases o.2.2 _ _ (s _ i) j with rfl|z|z
  · exact v
  · exact o.2.1 _ u _ v _ z
  exact (f _ i z).elim

theorem trace_bound (k : J = V.omegaOne ∨ J = V.omegaTwo) (c : Count V A)
    (d : ClosedDomains V P A) (r : Cut V P J Q) :
    ∃ a, V.mem a J ∧ ∀ p, V.mem p A → V.mem p Q → early V p a := by
  obtain ⟨S,e⟩ := V.cut A (V.env J) (fun s => V.mem (s 0) (s 1)) (by int16410)
  have x : V.sub S J := fun _ i => ((e _).mp i).2
  have y : Count V S := trans (sub_bound (fun _ i => ((e _).mp i).1)) c
  have u : ∃ a, V.mem a J ∧ V.sub S a := by
    rcases k with rfl|rfl
    · exact first_bound x y
    exact strict_bound x (trans y (count_bound V))
  obtain ⟨a,i,l⟩ := u
  refine ⟨a,i,?_⟩
  intro p m n t b
  obtain ⟨z,w⟩ := (r _).mp n
  exact l _ ((e _).mpr ⟨d _ _ z m b,w _ b⟩)

end IU13B2.Dyadic.InternalTree.Rise
