import SharpActualEMTicketFrames
import SharpDecodedDefFirstOrder
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- The literal decoder with the natural numbers, finite profiles and
tags as arguments. The power set and both pair components are named
by the formula itself. -/
def sharpEMTicketSyntaxAt (V : ZFCModel.{0})
    (w child masks z t1 t2 t3 t4 t5 t6 t7 P C el er ml mr mk fl fr bd : V.obj) : Prop :=
  V.Product w w P ∧
  (∃ Y, (∀ y, V.mem y Y ↔ V.sub y P) ∧
    ∀ c, V.mem c C ↔ ∃ e k i g, V.Map e w Y ∧ V.Map k w w ∧ V.mem i w ∧
      g = V.ordered e k ∧ c = V.ordered g i ∧ sharpParserRanks V child e k ∧
      (∀ tag a b d, V.mem tag w → sharpTagAt V e tag a b → sharpTagAt V e tag a d → b = d) ∧
      ∀ a, V.mem a w → ∃ m, V.mem m masks ∧
        ∀ t, V.mem t w → ((∃ j, sharpTagAt V e t a j) ↔ V.mem t m)) ∧
  V.Rel C w el (sharpRootRead V z) ∧
  V.Rel C w er (sharpRootRead V t1) ∧
  V.Rel C w ml (sharpRootRead V t2) ∧
  V.Rel C w mr (sharpRootRead V t3) ∧
  V.Rel C w mk (sharpRootRead V t4) ∧
  V.Rel C C fl (sharpChildRead V t5) ∧
  V.Rel C C fr (sharpChildRead V t6) ∧
  V.Rel C C bd (sharpChildRead V t7)

theorem sharp_em_ticket_syntax_at_def (V : ZFCModel.{0})
    (w child masks z t1 t2 t3 t4 t5 t6 t7 P C el er ml mr mk fl fr bd : Nat) :
    V.D (fun s => sharpEMTicketSyntaxAt V (s w) (s child) (s masks) (s z)
      (s t1) (s t2) (s t3) (s t4) (s t5) (s t6) (s t7) (s P) (s C)
      (s el) (s er) (s ml) (s mr) (s mk) (s fl) (s fr) (s bd)) := by
  unfold sharpEMTicketSyntaxAt Sets.Product Rel sharpRootRead sharpChildRead sharpParserRanks sharpTagAt
  repeat first | apply D.graph | apply D.sub | apply D.orderedEq | apply D.atom
               | apply D.atPair | apply D.equal | apply D.both | apply D.iff
               | apply D.imp | apply D.some | apply D.every

theorem sharp_em_ticket_syntax_at_exact (V : ZFCModel.{0})
    (P C el er ml mr mk fl fr bd : V.obj) :
    sharpEMTicketSyntaxAt V V.omega (sharpChildrenTags V) (sharpLiteralMasks V) V.empty
      (sharpTag V 1) (sharpTag V 2) (sharpTag V 3) (sharpTag V 4)
      (sharpTag V 5) (sharpTag V 6) (sharpTag V 7) P C el er ml mr mk fl fr bd ↔
      sharpLiteralSyntax V P C el er ml mr mk fl fr bd := by
  unfold sharpEMTicketSyntaxAt sharpLiteralSyntax
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  constructor
  · rintro ⟨Y,yp,h⟩
    have eq : Y = V.power P := V.laws.ext _ _ fun y => (yp _).trans (V.laws.power_spec _ _).symm
    subst Y
    intro c
    rw [h]
    exact ⟨fun ⟨e,k,i,_,em,km,io,rfl,r⟩ => ⟨e,k,i,em,km,io,r⟩,
      fun ⟨e,k,i,em,km,io,r⟩ => ⟨e,k,i,_,em,km,io,rfl,r⟩⟩
  · intro h
    refine ⟨V.power P,V.laws.power_spec _ ,fun c => ?_⟩
    rw [h]
    exact ⟨fun ⟨e,k,i,em,km,io,r⟩ => ⟨e,k,i,_,em,km,io,rfl,r⟩,
      fun ⟨e,k,i,_,em,km,io,rfl,r⟩ => ⟨e,k,i,em,km,io,r⟩⟩

/-- The full truth clauses read the specified code set, assignment
set and satisfaction relation. Quantified auxiliary witnesses include
the original internal rank on nodes. -/
def sharpEMTicketTruthAt (V : ZFCModel.{0})
    (w z A U C E T el er ml mr mk fl fr bd : V.obj) : Prop :=
  ∃ D K Y L R Q H,
    (∀ g, V.mem g E ↔ V.Map g w U) ∧ V.Product C E D ∧ V.Map K D w ∧
    (∀ i j, V.mem i D → (V.atPair L i j ∨ V.atPair R i j ∨ V.atPair H i j) →
      V.mem j D ∧ ∀ a b, V.atPair K j a → V.atPair K i b → V.mem a b) ∧
    (∀ p, V.mem p Y ↔ V.mem p D ∧
      ∃ c g, p = V.ordered c g ∧ sharpAtomic V el er ml mr mk A c g) ∧
    (∀ p, V.mem p Q ↔ V.mem p D ∧ ∃ c g b, p = V.ordered c g ∧ V.atPair bd c b) ∧
    V.Rel D D L (fun p q => ∃ c d g,
      p = V.ordered c g ∧ q = V.ordered d g ∧ V.atPair fl c d) ∧
    V.Rel D D R (fun p q => ∃ c d g,
      p = V.ordered c g ∧ q = V.ordered d g ∧ V.atPair fr c d) ∧
    (∀ p q, V.mem p D → V.mem q D →
      (V.atPair H p q ↔ ∃ c d g t x, p = V.ordered c g ∧ q = V.ordered d t ∧
        V.atPair bd c d ∧ V.mem x U ∧ sharpAssignmentPushAt V w z g t x)) ∧
    (∀ p, V.mem p T ↔ V.mem p D ∧ sharpTruthStep V Y L R Q H T p)

theorem sharp_em_ticket_truth_at_def (V : ZFCModel.{0})
    (w z A U C E T el er ml mr mk fl fr bd : Nat) :
    V.D (fun s => sharpEMTicketTruthAt V (s w) (s z) (s A) (s U) (s C) (s E)
      (s T) (s el) (s er) (s ml) (s mr) (s mk) (s fl) (s fr) (s bd)) := by
  unfold sharpEMTicketTruthAt Sets.Product Rel sharpAssignmentPushAt
  repeat first | apply sharp_atomic_definable | apply sharp_truth_step_definable
               | apply D.graph | apply D.orderedEq | apply D.atom | apply D.atPair
               | apply D.equal | apply D.succEq | apply D.both | apply D.iff
               | apply D.either | apply D.imp | apply D.some | apply D.every

end IU13B2.Dyadic.InternalTree.Loom
