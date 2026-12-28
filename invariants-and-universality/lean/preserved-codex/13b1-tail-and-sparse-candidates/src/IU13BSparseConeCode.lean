import IU13BSparseTraceCase

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}

open Cross InternalTree InternalTree.Reading InternalTree.SyntaxAll
variable (L : Presentation P) {yes : Bool} {θ : Formula}

open IU13B.ModelBT IU13B.ModelBT.Wadge TraceName

set_option maxHeartbeats 14000000 in
theorem good_formula : Uniform (fun M s => M.mem (s 0) (s 2) ∧
    SyntaxTree.Point M (s 1) (s 3) (s 5) (s 6) (s 0) ∧
    ∃ W, SyntaxTree.Represents M (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) W) := by
  unfold SyntaxTree.Point SyntaxTree.Represents SyntaxTree.Network Candidate.Bit Candidate.Slot
    Candidate.Val Candidate.Cert Candidate.Step SyntaxTree.Val SyntaxTree.Cert SyntaxTree.Step
  packetFO

theorem persistent (g : Generic P G) (a : Admits L g h r) :
    ∃ p ∈ G, ∀ {Z}, ∀ z : Generic P Z, p ∈ Z → Admits L z h r := by
  obtain ⟨φ,b⟩ := good_formula
  obtain ⟨o,W,i⟩ := base_names L
  let v := fun x => (labels_total M L.carrier x).choose
  let u := push r (push o (push W (push (v h) (push (v M.empty)
    (push (v (M.succ M.one)) (M.env (v M.empty)))))))
  have eq {Z} (z : Generic P Z) : φ.holds z.mem (z.name ∘ u) ↔ Admits L z h r := by
    refine (b (extension L z) (z.name ∘ u)).trans ?_
    change (z.mem (z.name r) (z.name W) ∧
      SyntaxTree.Point (extension L z) (z.name o) (z.name (v h)) (z.name (v (M.succ M.one)))
        (z.name (v M.empty)) (z.name r) ∧
      ∃ D, SyntaxTree.Represents (extension L z) (z.name o) (z.name W) _ _ _ _ _ D) ↔ _
    rw [(i z).1,(i z).2]
    rfl
  obtain ⟨p,m,t⟩ := (g.truth _ _).mp ((eq g).mpr a)
  exact ⟨p,m,fun z h₀ => (eq z).mp ((z.truth _ _).mpr ⟨p,h₀,t⟩)⟩

end IU13B1.Sparse
