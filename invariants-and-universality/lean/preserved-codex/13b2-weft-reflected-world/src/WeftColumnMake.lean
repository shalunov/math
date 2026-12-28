import WeftColumnRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

theorem slot_graphs (V : ZFCModel.{0}) (π z : V.obj) :
    ∃ L K, V.Rel V.omega V.omega L (pairRow V π z V.empty) ∧
      V.Rel V.omega V.omega K (pairRow V π z V.one) := by
  have row (k : V.obj) := V.relate V.omega V.omega (push π (push z (V.env k)))
    (fun s => pairRow V (s 2) (s 3) (s 4) (s 0) (s 1))
    (by unfold pairRow Bit Address; int16410)
  obtain ⟨L,w⟩ := row V.empty
  obtain ⟨K,v⟩ := row V.one
  exact ⟨L,K,w,v⟩

theorem recorded_deck (d : Grid V π) (m : V.mem i V.omega) (L K : V.obj) :
    ∃ z L' K', V.mem z (C V) ∧ deck V V.omega π z V.empty V.one V.two L' K' i ∧
      (∀ x y, V.mem x V.omega → V.mem y V.omega → (V.atPair L' x y ↔ V.atPair L x y)) ∧
      ∀ x y, V.mem x V.omega → V.mem y V.omega → (V.atPair K' x y ↔ V.atPair K x y) := by
  obtain ⟨z,r,h⟩ := table_bits d L K i
  obtain ⟨L',K',b,c⟩ := slot_graphs V π z
  have x := V.laws.infinity.1.1
  have y : V.mem V.one V.omega := V.laws.infinity.1.2 _ x
  have v : V.mem V.two V.omega := V.laws.infinity.1.2 _ y
  refine ⟨z,L',K',r,⟨b,c,m,fun n u => (h _ _ v u).trans ?_⟩,?_,?_⟩
  · simp only [bitTable,Ne.symm (zero_ne_two V),Ne.symm (one_ne_two V),false_and,false_or,true_and]
  · intro p q a j
    refine (b.2 _ _ a j).trans (pair_row_read d a j fun n u => (h _ _ x u).trans ?_)
    simp only [bitTable,zero_ne_one V,zero_ne_two V,false_and,or_false,true_and]
  intro p q a j
  refine (c.2 _ _ a j).trans (pair_row_read d a j fun n u => (h _ _ y u).trans ?_)
  simp only [bitTable,Ne.symm (zero_ne_one V),one_ne_two V,false_and,false_or,or_false,true_and]

end IU13B2.Dyadic.InternalTree.Loom
