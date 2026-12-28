import IU13BTraceArray
import TreeUniversal

namespace IU13B1.TraceName
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (childBound)
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 2500000


open IU13B2.Dyadic.InternalTree.SyntaxAll IU13B2.Dyadic.StemCode

def Test (V : ZFCModel.{0}) (o π d r X Y n t : V.obj) :=
  V.mem n t ∧ (∀ i, V.mem i t → V.mem i o ∧ V.mem i X) ∧ (∃ i, V.mem i t) ∧
  (∀ i, V.mem i t → ∀ j, V.mem j o → V.mem j X → Bit V π Y i j → V.mem j t) ∧
  (∀ i, V.mem i t → ∀ j, V.mem j t → ∃ k, V.mem k t ∧ Bit V π Y k i ∧ Bit V π Y k j) ∧
  ∀ i, V.mem i d → ∃ j, V.mem j t ∧ Bit V π r i j

theorem code : Uniform (fun V s => Test V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0)) := by
  unfold Test Bit Address
  packetFO

theorem guard (π d r X Y n : M.obj) :
    ∃ K, ∀ {G}, ∀ g : Generic P G, ∀ t,
      g.mem t (g.name K) ↔
        (extension L g).mem t ((extension L g).power (extension L g).omega) ∧
        Test (extension L g) (extension L g).omega (check L g π) (check L g d)
          (check L g r) (check L g X) (check L g Y) (check L g n) t := by
  obtain ⟨φ,m⟩ := code
  obtain ⟨o,c,h⟩ := base_names L
  let u := fun a => (labels_total M L.carrier a).choose
  let s := push o (push (u π) (push (u d) (push (u r) (push (u X) (push (u Y) (M.env (u n)))))))
  obtain ⟨K,w⟩ := restrict L c φ s
  refine ⟨K,?_⟩
  intro G g t
  rw [w g t,(h g).2]
  apply and_congr_right
  intro _
  refine (m (extension L g) (push t (g.name ∘ s))).trans ?_
  change Test (extension L g) (g.name o) _ _ _ _ _ _ _ ↔ _
  rw [(h g).1]
  rfl

end IU13B1.TraceName
