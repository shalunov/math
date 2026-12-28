import RiseMove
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

open SyntaxAll
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Construction Cross

variable (sys : System V P L T D₀ φ₀ ψ₀) (ha : V.mem a V.omegaTwo)
variable (left : Cut V P a Q) (right : Cut V P (V.succ a) R)

include sys ha left
theorem from_system :
    ∃ E, Restricted V L Q E ∧ Adapter V φ₀ ψ₀ V.omega V.empty Q E a T D₀ := by
  obtain ⟨X,E,N,J,s,h,⟨_,_,_,_,j,_⟩,⟨_,_,_,_,k,_⟩,d⟩ := sys.cells _ ha
  have b := restricted_site sys.base s ha
  have eq := V.laws.ext X Q fun p => (b p).trans (left p).symm
  subst X
  refine ⟨E,?_,_,_,_,_,j,k,d⟩
  intro p q
  constructor
  · intro u
    obtain ⟨i,l⟩ := h.2.1 _ _ u
    exact ⟨i,l,(sys.base.2.2 _ _ ((left _).mp i).1 ((left _).mp l).1).mpr ((s.2.2 _ _ i l).mp u)⟩
  rintro ⟨i,l,u⟩
  exact (s.2.2 _ _ i l).mpr ((sys.base.2.2 _ _ ((left _).mp i).1 ((left _).mp l).1).mp u)

include right
theorem real_lift (k : DescribesRequest θ₀) (count : Count V A)
    (ops : Agency V θ₀ Q (graph (cut_order sys.iter.orderOn left)).edges a R A)
    (st : Stems V Q A) (l : Launch V Q R a A) :
    Lift V Q R L a A := by
  obtain ⟨E,e,d⟩ := from_system sys ha left
  let Z := graph (cut_order sys.iter.orderOn left)
  let M : Presentation (internalOrder (cut_order sys.iter.orderOn left)) :=
    ⟨Q,E,fun _ => Iff.rfl,e⟩
  have w : Agency V θ₀ Z.carrier Z.edges a R A := by
    have t : Z.carrier = Q := graph_carrier _
    rw [t]
    exact ops
  have s : Schematic V V.omegaTwo V.omega P L T D₀ :=
    ⟨sys.iter.conditions,sys.iter.order,sys.iter.transitive,sys.iter.strengthen⟩
  exact move V sys.firstCode sys.secondCode k P L T D₀ s a (V.succ a) Q R E ha
    (fun z => V.mem_succ _ _) left right e d A count (agency_change Z M w) st l

end IU13B2.Dyadic.InternalTree.Rise
