import AlgebraAPI1645
import Test1645

/-! Reading Boolean tables from embeddings. Each test is on a single
guest, with no host, covering list, or cardinal minimum in its statement.
The receiver vanishes off the domain of the named operation. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal IU1631 IU1632
universe u

def GroupTests (B : Type u) [CompleteBooleanAlgebra B] (a : Cardinal.{u}) (L : Law) : Prop :=
  ∀ q : B, ⊥ < q → ∀ A : (Axis.{u} 2 → Color a) → B,
    ∃ t ≤ q, ⊥ < t ∧ ∃ G : GroupName B a, L.holds t G ∧
      ∃ R S : Color a → Val B a, (∀ z, G.has t (R z)) ∧ (∀ z, G.has t (S z)) ∧
        ∀ x, t ⊓ (G.mul (R (x ⟨0⟩)) (S (x ⟨1⟩))).agree
          (G.mul (S (x ⟨1⟩)) (R (x ⟨0⟩))) = t ⊓ A x

def TensorTests (B I : Type u) [CompleteBooleanAlgebra B] (a : Cardinal.{u}) : Prop :=
  ∀ q : B, ⊥ < q → ∀ A : (I → Color a) → B,
    ∃ t ≤ q, ⊥ < t ∧ ∃ T : TensorName B I a, T.Laws t ∧
      ∃ f : Lab B I a a, (∀ i z, (T.input i).has t (f i z)) ∧
        ∀ x, t ⊓ (T.op (fun i => f i (x i))).agree T.output.unit = t ⊓ A x

variable {B I : Type u} [CompleteBooleanAlgebra B] {a κ : Cardinal.{u}}

namespace Readback
open scoped Classical

/-- A Boolean test need only be local on hosts that satisfy the laws. -/
def guarded (P : Prop) (F : (I → Val B κ) → B)
    (stable : P → ∀ q : B, ∀ x y, q ≤ F x → (∀ i, q ≤ (x i).agree (y i)) → q ≤ F y) :
    BitHost B I κ where
  run x := if P then F x else ⊥
  congr := by
    intro q x y h
    by_cases ok : P
    · simp only [ite_eq_left ok]
      exact le_antisymm
        (le_inf inf_le_left (stable ok _ x y inf_le_right (fun i => inf_le_left.trans (h i))))
        (le_inf inf_le_left (stable ok _ y x inf_le_right (fun i =>
          inf_le_left.trans ((h i).trans_eq (Index.agree_symm _ _)))))
    · simp only [ite_eq_right ok]

theorem restrict {p q b c : B} (h : q ≤ p) (e : p ⊓ b = p ⊓ c) : q ⊓ b = q ⊓ c := by
  simpa only [← inf_assoc, inf_eq_left.mpr h] using congrArg (fun z => q ⊓ z) e

theorem embedding_agree {G : GroupName B a} {H : GroupName B κ} {p : B}
    {f : Val B a → Val B κ} (hf : G.embedsBy H p f)
    {x y : Val B a} (hx : G.has p x) (hy : G.has p y) :
    p ⊓ (f x).agree (f y) = p ⊓ x.agree y := by
  refine le_antisymm (le_inf inf_le_left ?_) (le_inf inf_le_left ?_)
  · exact (hf.2.1 _ inf_le_left x y (inf_le_left.trans hx) (inf_le_left.trans hy)).mpr
      inf_le_right
  · exact (hf.2.1 _ inf_le_left x y (inf_le_left.trans hx) (inf_le_left.trans hy)).mp
      inf_le_right

def commutes (p : B) (H : GroupName B κ) (x : Axis.{u} 2 → Val B κ) : B :=
  (p ⊓ (H.carrier (x ⟨0⟩) ⊓ H.carrier (x ⟨1⟩))) ⊓
    (H.mul (x ⟨0⟩) (x ⟨1⟩)).agree (H.mul (x ⟨1⟩) (x ⟨0⟩))

def groupHost (p : B) (H : GroupName B κ) : BitHost B (Axis.{u} 2) κ :=
  guarded (H.Laws p) (commutes p H) (by
    intro h q x y hx he
    have hq : q ≤ p := hx.trans (inf_le_left.trans inf_le_left)
    have h0 : H.has q (x ⟨0⟩) := hx.trans (inf_le_left.trans (inf_le_right.trans inf_le_left))
    have h1 : H.has q (x ⟨1⟩) := hx.trans (inf_le_left.trans (inf_le_right.trans inf_le_right))
    refine le_inf (le_inf hq (le_inf (h.ext q hq _ _ h0 (he ⟨0⟩)) (h.ext q hq _ _ h1 (he ⟨1⟩)))) ?_
    exact (le_inf le_rfl (hx.trans inf_le_right)).trans
      (Test.congr_le (h.mul_congr q hq _ _ _ _ h0 h1 (he ⟨0⟩) (he ⟨1⟩))
        (h.mul_congr q hq _ _ _ _ h1 h0 (he ⟨1⟩) (he ⟨0⟩))))

def zeroTest (p : B) (H : TensorName B I κ) (x : I → Val B κ) : B :=
  (p ⊓ (⨅ i, (H.input i).carrier (x i))) ⊓ (H.op x).agree H.output.unit

def tensorHost (p : B) (H : TensorName B I κ) : BitHost B I κ :=
  guarded (H.Laws p) (zeroTest p H) (by
    intro h q x y hx he
    have hq : q ≤ p := hx.trans (inf_le_left.trans inf_le_left)
    have hX : H.typed q x := fun i => (hx.trans (inf_le_left.trans inf_le_right)).trans
      (iInf_le _ i)
    have hY : H.typed q y := fun i => (h.inputs i).1.ext q hq _ _ (hX i) (he i)
    exact le_inf (le_inf hq (le_iInf hY))
      (Test.trans ((h.congr q hq x y hX hY he).trans_eq (Index.agree_symm _ _))
        (hx.trans inf_le_right)))

end Readback

open Readback in
theorem groupRead {L : Law} (test : GroupTests B a L) (i : Bool) :
    (groups B a κ L i).Coding (bits B (Axis.{u} 2) a κ) := by
  intro p
  refine ⟨groupHost p, fun _ _ => trivial, ?_⟩
  intro q hq hqp A _
  obtain ⟨t,htq,ht,G,hG,R,S,hR,hS,read⟩ := test q hq A
  refine ⟨t,ht,htq,G,hG,?_⟩
  rintro H host r hr hrt ⟨f,hf⟩
  have ok : H.Laws p := by
    change (if i then L.holds p H else H.Laws p) at host
    cases i
    · exact host
    · exact host.1
  refine ⟨r,hr,le_rfl,fun j z => if j.down = 0 then f (R z) else f (S z),?_⟩
  intro x
  let u := R (x ⟨0⟩)
  let v := S (x ⟨1⟩)
  have hu : G.has r u := hrt.trans (hR _)
  have hv : G.has r v := hrt.trans (hS _)
  have hmem : r ≤ p ⊓ (H.carrier (f u) ⊓ H.carrier (f v)) :=
    le_inf (hrt.trans (htq.trans hqp))
      (le_inf (hf.1 _ le_rfl _ hu) (hf.1 _ le_rfl _ hv))
  simp only [groupHost, guarded, ite_eq_left ok]
  change r ⊓ ((p ⊓ (H.carrier (f u) ⊓ H.carrier (f v))) ⊓
    (H.mul (f u) (f v)).agree (H.mul (f v) (f u))) = r ⊓ A x
  rw [← inf_assoc, inf_eq_left.mpr hmem]
  exact (Test.congr (hf.2.2.1 _ le_rfl _ _ hu hv) (hf.2.2.1 _ le_rfl _ _ hv hu)).symm.trans
    ((embedding_agree hf (hG.1.mul_mem _ hrt _ _ hu hv) (hG.1.mul_mem _ hrt _ _ hv hu)).trans
      (restrict hrt (read x)))

open Readback in
theorem tensorRead (test : TensorTests B I a) :
    (tensors B I a κ).Coding (bits B I a κ) := by
  intro p
  refine ⟨tensorHost p, fun _ _ => trivial, ?_⟩
  intro q hq hqp A _
  obtain ⟨t,htq,ht,T,hT,l,hl,read⟩ := test q hq A
  refine ⟨t,ht,htq,T,hT,?_⟩
  rintro H host r hr hrt ⟨f,g,hf,hg,hop⟩
  have ok : H.Laws p := host
  refine ⟨r,hr,le_rfl,fun i z => f i (l i z),?_⟩
  intro x
  let u := fun i => l i (x i)
  have hu : T.typed r u := fun i => hrt.trans (hl i _)
  have hmem : r ≤ p ⊓ (⨅ i, (H.input i).carrier (f i (u i))) :=
    le_inf (hrt.trans (htq.trans hqp)) (le_iInf fun i => (hf i).1 _ le_rfl _ (hu i))
  simp only [tensorHost, guarded, ite_eq_left ok]
  change r ⊓ ((p ⊓ (⨅ i, (H.input i).carrier (f i (u i)))) ⊓
    (H.op (fun i => f i (u i))).agree H.output.unit) = r ⊓ A x
  rw [← inf_assoc, inf_eq_left.mpr hmem]
  exact (Test.congr (hop _ le_rfl u hu) hg.2.2.2).symm.trans
    ((embedding_agree hg (hT.mem _ hrt u hu) (hrt.trans hT.out.1.unit_mem)).trans
      (restrict hrt (read x)))

end IU1645
end

#print axioms IU1645.Readback.embedding_agree
#print axioms IU1645.Readback.groupHost
#print axioms IU1645.Readback.tensorHost
#print axioms IU1645.groupRead
#print axioms IU1645.tensorRead
