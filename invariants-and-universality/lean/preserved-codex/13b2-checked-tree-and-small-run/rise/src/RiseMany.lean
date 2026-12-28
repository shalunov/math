import RiseClub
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

def CoversTrace (V : ZFCModel.{0}) (P Q L S o q : V.obj) :=
  ∃ A, V.AtMost A o ∧ V.mem o A ∧ V.sub S A ∧ ClosedDomains V P A ∧ Reading.Master V Q L A q

theorem small_trace (M : Presentation O) (P S : V.obj)
    (dense : ∀ p, O.valid p → ∃ q, Refines O q p ∧ CoversTrace V P M.carrier M.edges S V.omega q)
    (g : Generic O G) :
    ∃ A, Count V A ∧ V.mem V.omega A ∧ V.sub S A ∧ ClosedDomains V P A ∧
      Hits V M.carrier M.edges A G := by
  obtain ⟨D,l⟩ := V.cut M.carrier (push P (push M.carrier (push M.edges (push S (V.env V.omega)))))
    (fun s => CoversTrace V (s 1) (s 2) (s 3) (s 4) (s 5) (s 0))
    (by
      unfold CoversTrace ClosedDomains support Reading.Master DenseOn Bank13B2.common
      repeat first | apply ZFCModel.D.atMost | apply ZFCModel.D.atPair
                   | apply ZFCModel.D.both | apply ZFCModel.D.sub | apply ZFCModel.D.atom
                   | apply ZFCModel.D.every | apply ZFCModel.D.imp | apply ZFCModel.D.some)
  change ∀ q, V.mem q D ↔ V.mem q M.carrier ∧ CoversTrace V P M.carrier M.edges S V.omega q at l
  have m : DenseOn V M.carrier M.edges D := by
    refine ⟨fun _ h => ((l _).mp h).1,?_⟩
    intro p i
    obtain ⟨q,r,h⟩ := dense _ ((M.valid _).mp i)
    exact ⟨_,(l _).mpr ⟨(M.valid _).mpr r.1,h⟩,(M.edge _ _).mpr r⟩
  obtain ⟨q,z,u⟩ := (to_meets M g).meets _ m
  obtain ⟨_,A,a,b,c,d,e⟩ := (l _).mp z
  exact ⟨_,a,b,c,d,master_hits M e g u⟩

theorem all_readers (sys : System V P L T D₀ φ₀ ψ₀) (j : V.mem J V.omegaTwo ∨ J = V.omegaTwo)
    (k : Cut V P J Q) (M : Presentation (internalOrder (cut_order sys.iter.orderOn k)))
    (S : V.obj) (c : Count V S) (g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G) :
    ∃ A, Count V A ∧ V.mem V.omega A ∧ V.sub S A ∧ ClosedDomains V P A ∧
      Hits V M.carrier M.edges A G := by
  apply small_trace M P S _ g
  intro p i
  obtain ⟨_,_,_,A,_,_,_,_,_,_,_,_,_,_,_,w,e,d⟩ :=
    prepare_full sys M S V.empty c [] [p,J]
  have a := d p (by simp)
  have t := w.collapse.hull
  have m : Works V P L A J := by
    rcases j with b|rfl
    · exact every_cut sys e b (d _ (by simp))
    intro R l p' p₀ p₁
    obtain rfl := cut_unique l (whole sys.iter)
    exact master sys e p₀ p₁
  obtain ⟨q,l,s⟩ := m _ k p i a
  exact ⟨_,⟨s.1,i,l⟩,_,t.count,t.nat,w.coords,e.2.2.1,(master_graph _ M).mpr s⟩

end IU13B2.Dyadic.InternalTree.Rise
