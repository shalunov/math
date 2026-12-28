import IU13BTailReverse

namespace IU13B1.Tail
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d s t u v n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}


open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode IU13B2.Dyadic.Fragment
variable {π τ : V.obj}

def ListedHull (V : ZFCModel.{0}) (J L S p o q : V.obj) :=
  ∃ A, V.AtMost A o ∧ V.mem p A ∧ V.mem J A ∧ V.sub S A ∧
    Tests V J L A ∧ Reading.Master V J L A q

theorem listed_set (J L S p : V.obj) :
    ∃ B, ∀ q, V.mem q B ↔ V.mem q J ∧ ListedHull V J L S p V.omega q := by
  obtain ⟨B,b⟩ := V.cut J (push J (push L (push S (push p (V.env V.omega)))))
    (fun s => ListedHull V (s 1) (s 2) (s 3) (s 4) (s 5) (s 0))
    (by
      unfold ListedHull Reading.Tests Reading.Fork Reading.Master DenseOn Bank13B2.common
      apply ZFCModel.D.some
      apply ZFCModel.D.both
      · apply ZFCModel.D.atMost
      int16410)
  exact ⟨B,b⟩

theorem listed (sys : System V P L T D φ ψ) (i : V.mem d V.omegaTwo) (t : Cut V P d J)
    (M : Presentation (internalOrder (cut_order sys.iter.orderOn t)))
    (h : Generic (internalOrder (cut_order sys.iter.orderOn t)) G)
    (s : Count V S) (p : V.obj) :
    ∃ q ∈ G, ListedHull V M.carrier M.edges S p V.omega q := by
  obtain ⟨B,k⟩ := listed_set (V := V) M.carrier M.edges S p
  have m : DenseOn V M.carrier M.edges B := by
    refine ⟨fun _ u => ((k _).mp u).1,?_⟩
    intro r r₀
    obtain ⟨_,_,_,A,_,_,_,_,_,_,_,_,_,_,_,w,j,_,_,f⟩ :=
      cut_reader sys i t M S V.empty s [] [r,p]
    obtain ⟨q,b,ref,_⟩ := f r ((M.valid _).mp r₀) (j r (by simp))
    exact ⟨q,(k _).mpr ⟨b.1,A,w.collapse.hull.count,j p (by simp),w.old,w.coords,w.tests,b⟩,
      (M.edge _ _).mpr ref⟩
  obtain ⟨q,z,u⟩ := (to_meets M h).meets _ m
  exact ⟨q,u,((k _).mp z).2⟩

end IU13B1.Tail
