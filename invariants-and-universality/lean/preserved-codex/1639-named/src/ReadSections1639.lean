import SectionLaws1639
import RealizeArrow1639

/-! Converse evaluation for the original word tester. This includes
assignments whose labels are available only on a smaller piece. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
namespace IU1639.NamedGroup
universe u v
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B] {q : B}

namespace Fiber
variable (K : Fiber κ B)

theorem extend_label (hp : q ≤ K.p) (i : Slot κ) (hi : q ≤ K.A.1 i) :
    ∃ x : K.Point, q ≤ x.val i := by
  let F (j) := K.A.1 j ⊓ (q ⇨ bit B (i = j))
  have hf : K.p ≤ ⨆ j, F j := by
    rw [← sup_inf_inf_compl (x := K.p) (y := q)]
    refine sup_le (le_iSup_of_le i (le_inf (inf_le_right.trans hi)
      (over fun _ _ _ => le_top.trans (bit_pos rfl).ge))) ?_
    refine (1 : K.Point).decide inf_le_left fun j _ hs hj =>
      le_iSup_of_le j (le_inf (hj.trans ((1 : K.Point).typed j)) ?_)
    exact over fun _ ht he => ((le_inf he ((ht.trans hs).trans inf_le_right)).trans_eq
      inf_compl_eq_bot).trans bot_le
  obtain ⟨x,hx⟩ := K.select F hf (fun _ => inf_le_right.trans inf_le_left)
  refine ⟨x,x.decide hp fun j _ hs hj => ?_⟩
  have he := down (hj.trans ((hx j).trans inf_le_right)) hs
  exact split_bit he fun e => e.symm ▸ hj

theorem produces {n : ℕ} (x : ℕ → K.Point) (v : Fin n → Slot κ)
    (hv : ∀ i, q ≤ (x i.val).val (v i))
    (w : GroupWord) (hw : arity w ≤ n) (z : Slot κ) (hz : q ≤ (w.eval x).val z) :
    q ≤ wordTruth K.A.2 v w z := by
  induction w generalizing q z with
  | one =>
    change q ≤ (1 : K.Point).val z at hz
    exact K.product hz hz (by rw [one_mul];exact hz)
  | var i =>
    have h : i < n := hw
    exact le_iSup_of_le h ((x i).only hz (hv ⟨i,h⟩))
  | inv w ih =>
    let y := w.eval x
    have hp := hz.trans ((y⁻¹).small z)
    refine y.decide hp fun a _ hs ha => le_iSup_of_le a
      (le_inf (ih (fun i => hs.trans (hv i)) hw a ha) ?_)
    refine (1 : K.Point).decide (hs.trans hp) fun e _ ht he => le_iSup_of_le e
      (le_inf (K.product he he (by rw [one_mul];exact he)) ?_)
    have h := (ht.trans hs).trans hz
    change _ ≤ (y⁻¹).val z at h
    exact K.product (ht.trans ha) h (by rw [mul_inv_cancel];exact he)
  | mul w y ih iy =>
    obtain ⟨hw,hy⟩ := max_le_iff.mp (show max (arity w) (arity y) ≤ n from hw)
    have hp := hz.trans (((w.eval x)*(y.eval x)).small z)
    refine (w.eval x).decide hp fun a _ hs ha => le_iSup_of_le a
      (le_inf (ih (fun i => hs.trans (hv i)) hw a ha) ?_)
    refine (y.eval x).decide (hs.trans hp) fun b _ ht hb => le_iSup_of_le b
      (le_inf (iy (fun i => (ht.trans hs).trans (hv i)) hy b hb) ?_)
    exact K.product (ht.trans ha) hb ((ht.trans hs).trans hz)

theorem model_iff (R : ℕ → B) :
    K.p ≤ modelTest R K.A ↔ SectionModels K.p R K.congruence := by
  refine ⟨K.models,fun hm => le_inf K.valid (le_iInf fun e => over fun _ hp he =>
    le_iInf fun v => over fun s hs hv => ?_)⟩
  have ht := hs.trans hp
  choose f hf using fun i => K.extend_label ht (v i) (hv.trans (iInf_le _ i))
  let x := extendTuple f
  have hh (i : Fin (equationArity e)) : s ≤ (x i.val).val (v i) := by
    simpa only [x,extendTuple,dite_eq_left i.isLt] using hf i
  have eq := (le_inf ht (hs.trans he)).trans (hm e x)
  refine (e.1.eval x).decide ht fun z _ hz h => le_iSup_of_le z ?_
  exact le_inf (K.produces x v (fun i => hz.trans (hh i)) e.1 (le_max_left _ _) z h)
    (K.produces x v (fun i => hz.trans (hh i)) e.2 (le_max_right _ _) z
      (K.transports (hz.trans eq) h))

end Fiber

def comm (x y : GroupWord) := ((x.mul y).mul x.inv).mul y.inv

def wordTwo : GroupWord × GroupWord :=
  (comm (comm (.var 0) (.var 1)) (.var 2), .one)

theorem eval_two {G : Type u} [Group G] (v : ℕ → G) :
    wordTwo.1.eval v = ⁅⁅v 0,v 1⁆,v 2⁆ := by
  simp only [wordTwo,comm,GroupWord.eval,commutatorElement_def]

def twoCode (B : Type v) [CompleteBooleanAlgebra B] : ℕ → B :=
  fun n => bit B (n = equationCode wordTwo)

def failsTwo {C : Type v} [CompleteBooleanAlgebra C] (κ : Cardinal.{u}) (R : ℕ → C) : C :=
  ⨆ A : Table κ C, modelTest R A ⊓ (modelTest (twoCode C) A)ᶜ

theorem force_two (K : Fiber κ B) (h : ∀ a b c : K.Point, K.p ≤
    K.congruence.eq ⁅⁅a,b⁆,c⁆ 1) : K.p ≤ modelTest (twoCode B) K.A := by
  apply (K.model_iff _).mpr
  intro e v
  by_cases he : equationCode e = equationCode wordTwo
  case neg => exact (inf_le_right.trans (bit_neg he).le).trans bot_le
  obtain rfl := equationCode.injective he
  rw [eval_two]
  exact inf_le_left.trans (h _ _ _)

theorem read_two {G : Type u} [Group G] (s : G ↪ Slot κ) :
    modelTest (twoCode Prop) (guestCode s) ↔ ∀ a b c : G, ⁅⁅a,b⁆,c⁆ = 1 := by
  rw [code_model]
  constructor
  · intro h a b c
    let v : ℕ → G := fun n => if n = 0 then a else if n = 1 then b else c
    have he : wordTwo ∈ equations (twoCode Prop) :=
      by change bit Prop (equationCode wordTwo = equationCode wordTwo)
         rw [bit_prop]
    have hh := h wordTwo he v
    rw [eval_two] at hh
    exact hh
  · intro h e he v
    change bit Prop (equationCode e = equationCode wordTwo) at he
    rw [bit_prop] at he
    obtain rfl := equationCode.injective he
    rw [eval_two]
    exact h _ _ _

theorem read_failure (hk : ℵ₀ ≤ κ) (V : ℕ → Prop) :
    failsTwo κ V ↔ ¬GroupLaw.{u} (equations V) := by
  simp only [failsTwo,iSup_Prop_eq,inf_Prop_eq]
  constructor
  · rintro ⟨A,hA,hn⟩ h
    obtain ⟨G,_,a,rfl⟩ := realize A hA.1
    exact hn ((read_two a).mpr (h G ((code_model V a).mp hA)))
  · intro h
    obtain ⟨A,hA,x,y,z,hn⟩ := (not_group_iff (equations V)).mp h
    let : Group A.verts := A.group
    have hs : #A.verts ≤ κ := (mk_subtype_le _).trans ((mk_ord_toType _).le.trans hk)
    let a := IU.Root.Ch17.JointGroups.toOrdinalSlots hs
    exact ⟨guestCode a,(code_model V a).mpr ((boundedCode_iff _ A).mp hA),
      fun hc => hn ((read_two a).mp hc x y z)⟩

end IU1639.NamedGroup
