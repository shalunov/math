import RiseSuborder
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


theorem localized (sys : System V P L T D₀ φ₀ ψ₀)
    (j : J = V.omegaOne ∨ J = V.omegaTwo) (k : Cut V P J Q)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G)
    (x : (extension M g).obj) :
    ∃ a R, V.mem a J ∧ ∃ l : Cut V P a R,
      ∃ h : Generic (internalOrder (cut_order sys.iter.orderOn l)) (segment V G R),
        let N := Cross.graph (cut_order sys.iter.orderOn l)
        let E := extension N h
        ∃ y, E.mem y (C E) ∧ ∀ i, V.mem i V.omega →
          ((extension M g).mem (IU11121.Extension.check M g i) x ↔
            E.mem (IU11121.Extension.check N h i) y) := by
  obtain ⟨τ,rfl⟩ := as_name g x
  obtain ⟨a,R,i,l,A,b,π,d,r,v,w,u,t⟩ := reader_inside sys j k M τ g
  have o : V.Ordinal J ∧ V.sub J V.omegaTwo := by
    rcases j with rfl|rfl
    · exact ⟨V.laws.omegaOne_spec.1.1,V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1⟩
    exact ⟨V.laws.omegaTwo_spec.1.1,refl _⟩
  have h := earlier_generic sys.iter o.1 k l (o.1.1 _ i) (o.2 _ i) g
  refine ⟨_,_,i,l,h,?_⟩
  intro N E
  let e := checkInclusion N h
  obtain ⟨s,_,c⟩ := real_stream (M := N) h w.domain
  obtain ⟨y,y₀,z⟩ := scan_real E (e.j π) (e.j v) s
  refine ⟨_,y₀,?_⟩
  intro n m
  rw [w.digit g ((w.test G).mpr u) n m,t]
  have mn : E.mem (e.j n) E.omega := e.natural ▸ (e.mem _ _).mpr m
  exact (c.scan _).symm.trans (z _ mn).symm

theorem countable_stage (sys : System V P L T D₀ φ₀ ψ₀)
    (k : Cut V P V.omegaOne Q)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G) :
    ∀ x, (extension M g).mem x (C (extension M g)) →
    ∃ a R, V.mem a V.omegaOne ∧ Count V a ∧ ∃ l : Cut V P a R,
      ∃ h : Generic (internalOrder (cut_order sys.iter.orderOn l)) (segment V G R),
        let N := Cross.graph (cut_order sys.iter.orderOn l)
        let E := extension N h
        ∃ y, E.mem y (C E) ∧ ∀ i, V.mem i V.omega →
          ((extension M g).mem (IU11121.Extension.check M g i) x ↔
            E.mem (IU11121.Extension.check N h i) y) := by
  intro x _
  obtain ⟨a,R,i,b⟩ := localized sys (.inl rfl) k M g x
  exact ⟨a,R,i,below_one i,b⟩

end IU13B2.Dyadic.InternalTree.Rise
