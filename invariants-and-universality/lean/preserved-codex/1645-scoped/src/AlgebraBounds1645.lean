import JumpAPI1645
import BasicBounds1645
import Count1645
import Trivial1645
import PadExists1645
import PadTensor1645
import PadLaw1645
import Restrict1645

/-! Unconditional bounds for every group and tensor class, including
arbitrary external hosts. We count the actual names in the ground model
and extend each locally admissible guest to a global host. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal IU1631
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {a κ : Cardinal.{u}}
  {τ : Ordinal.{u}} {p : B} {L : Law}

theorem forgetLaw (i : Bool) (h : (groups B a κ L true).Cover τ p) :
    (groups B a κ L i).Cover τ p := by
  cases i with
  | true => exact h
  | false =>
    obtain ⟨F,hF,hG⟩ := h
    exact ⟨F,fun j => (hF j).1,hG⟩

theorem groupUpper (d : DecoderResult κ) (ha : ℵ₀ ≤ a) (hak : a ≤ κ)
    (L : Law) (i : Bool) : (groupProblem a κ L i).Cover (Order.succ κ).ord ⊤ := by
  apply forgetLaw i
  let e := Pad.fromLE (CohenBA κ) ha hak
  have t := d.forcing.transfer
  have hs := (groupCount d.arithmetic.infinite hak t.size t.count).trans_eq d.arithmetic.power
  refine Problem.coverOfCount _ hs (groupWitness ha L _) ?_
  intro q G hG
  exact ⟨e.group q G,e.group_holds L hG,e.E,e.group_embeds q G⟩

theorem tensorUpper (d : DecoderResult κ) (ha : ℵ₀ ≤ a) (hak : a ≤ κ) (n : ℕ) :
    (tensorProblem n a κ).Cover (Order.succ κ).ord ⊤ := by
  let e := Pad.fromLE (CohenBA κ) ha hak
  have t := d.forcing.transfer
  have hs := (tensorCount (I := axes.{u} n) d.arithmetic.infinite hak t.size
    t.count).trans_eq d.arithmetic.power
  refine Problem.coverOfCount _ hs (tensorWitness ha _) ?_
  intro q G hG
  exact ⟨e.tensor q G,e.tensor_laws hG,e.tensor_embeds q G⟩

theorem smallAlgebra (d : DecoderResult κ) (ha : ℵ₀ ≤ a) (hak : a ≤ κ) (h : a ≤ ℵ₁)
    (c : AlgebraConstructions (CohenBA κ) a κ) : AtValue a κ 1 := by
  have b := d.small a ha hak h
  refine ⟨b,fun n => ?_,fun L i => ?_⟩
  · exact Problem.ofBounds
      (fun p => (c.tensorHost h d.sequences.1 n).cover ((b n).weakCover p))
      (Problem.shorterOne _ (tensorWitness ha))
  · exact Problem.ofBounds
      (fun p => forgetLaw i ((c.groupHost h d.sequences.1 L).cover ((b 0).weakCover p)))
      (Problem.shorterOne _ (groupWitness ha L))

theorem largeAlgebra (d : DecoderResult κ) (ha : ℵ_ 2 ≤ a) (hak : a ≤ κ)
    (c : AlgebraConstructions (CohenBA κ) a κ) : AtValue a κ (Order.succ κ) := by
  have hi := (aleph0_le_aleph _).trans ha
  have b := d.large a ha hak
  refine ⟨b,fun n => ?_,fun L i => ?_⟩
  · refine Problem.exactOfTop _ (tensorRestrict _ a κ) (tensorUpper d hi hak n) ?_
    intro τ ht p hp hc
    exact (b n).bitExact.shorter τ ht p hp ((tensorRead (c.tensorGuest ha n)).cover hc)
  · refine Problem.exactOfTop _ (groupRestrict a κ L i) (groupUpper d hi hak L i) ?_
    intro τ ht p hp hc
    exact (b 0).bitExact.shorter τ ht p hp ((groupRead (c.groupGuest ha L) i).cover hc)

end IU1645
end
#print axioms IU1645.groupUpper
#print axioms IU1645.tensorUpper
#print axioms IU1645.smallAlgebra
#print axioms IU1645.largeAlgebra
