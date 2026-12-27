import WZero1796

/-! Neighborhoods in the quotient are images of the original neighborhoods.
Saturation can enlarge them. A single smaller test always suffices. -/
noncomputable section
namespace FixedCardinal.SectionHost.ZeroQuot
open EastonBV EastonBV.Name Ascent
universe u
variable {V : Field.{u}} {a : Free.{u}} {b : C.{u}} {x y : W.{u}}

def family (V : Field.{u}) (u : Free.{u} → C.{u}) : W.{u} := .sup Free (cls V) u
def carrier (V : Field.{u}) := family V (fun _ => ⊤)
def ball (V : Field.{u}) (i : Label.{u}) := family V (near V i)

lemma coef (V : Field.{u}) (u : Free.{u} → C.{u}) (x : W.{u}) :
    mem x (family V u) = ⨆ a, u a ⊓ beq x (cls V a) := rfl

lemma inside (h : b ≤ beq x (cls V a)) : b ≤ mem x (carrier V) :=
  by rw [carrier,coef]; exact le_iSup_of_le a (le_inf le_top h)

lemma member (V : Field.{u}) (a : Free.{u}) : mem (cls V a) (carrier V) = ⊤ :=
  top_unique (inside (diag _ _))

lemma pieces {r : C.{u}} (h : b ≤ mem x (carrier V))
    (f : ∀ a, b ⊓ beq x (cls V a) ≤ r) : b ≤ r := by
  rw [carrier,coef] at h
  simp only [top_inf_eq] at h
  apply (le_inf le_rfl h).trans
  rw [inf_iSup_eq]
  exact iSup_le f

def group (V : Field.{u}) : WGroup.{u} where
  carrier := carrier V
  unit := cls V (1 : Free)
  prod := times V
  inv := neg V
  one := member V _
  closed := by
    intro x y
    apply pieces (V := V) (x := x) inf_le_left
    intro a
    apply pieces (V := V) (x := y) (inf_le_left.trans inf_le_right)
    intro c
    exact inside (mul_eq (inf_le_left.trans (inf_le_right : _ ⊓ beq x (cls V a) ≤ _))
      (inf_le_right : _ ⊓ beq y (cls V c) ≤ _))
  iclosed := by
    intro x
    exact pieces le_rfl fun a => inside (neg_eq (inf_le_right : _ ⊓ beq x (cls V a) ≤ _))
  cong := by
    intro x y z w
    refine mix_congr _ fun i => ?_
    rw [← inf_assoc,piece inf_le_left,inf_right_comm,piece inf_le_right,inf_right_comm,inf_assoc]
  icong := fun _ _ => mix_congr _ (fun _ => piece le_rfl _)
  assoc := by
    intro x y z
    apply pieces (V := V) (x := x) (inf_le_left.trans inf_le_left)
    intro a
    apply pieces (V := V) (x := y) (inf_le_left.trans (inf_le_left.trans inf_le_right))
    intro c
    apply pieces (V := V) (x := z) (inf_le_left.trans (inf_le_left.trans inf_le_right))
    intro d
    let p := ((mem x (carrier V) ⊓ mem y (carrier V) ⊓ mem z (carrier V)) ⊓ beq x (cls V a) ⊓
      beq y (cls V c)) ⊓ beq z (cls V d)
    have ha : p ≤ beq x (cls V a) := inf_le_left.trans (inf_le_left.trans inf_le_right)
    have hc : p ≤ beq y (cls V c) := inf_le_left.trans inf_le_right
    have hd : p ≤ beq z (cls V d) := inf_le_right
    have e := mul_eq (mul_eq ha hc) hd
    rw [mul_assoc] at e
    exact comp e (flip (mul_eq ha (mul_eq hc hd)))
  left := by
    intro x
    apply pieces le_rfl
    intro a
    have e := mul_eq (diag (mem x (carrier V) ⊓ beq x (cls V a)) (cls V (1:Free)))
      (inf_le_right : _ ≤ beq x (cls V a))
    rw [one_mul] at e
    exact comp e (flip inf_le_right)
  right := by
    intro x
    apply pieces le_rfl
    intro a
    have e := mul_eq (inf_le_right : _ ≤ beq x (cls V a))
      (diag (mem x (carrier V) ⊓ beq x (cls V a)) (cls V (1:Free)))
    rw [mul_one] at e
    exact comp e (flip inf_le_right)
  cancel := by
    intro x
    apply pieces le_rfl
    intro a
    have e : mem x (carrier V) ⊓ beq x (cls V a) ≤ beq x (cls V a) := inf_le_right
    simpa only [inv_mul_cancel] using mul_eq (neg_eq e) e

lemma in_ball (i : Label.{u}) (h : b ≤ beq x (cls V a)) (ha : b ≤ near V i a) :
    b ≤ mem x (ball V i) := by
  rw [ball,coef]
  exact le_iSup_of_le a (le_inf ha h)

theorem smaller (V : Field.{u}) (i : Label.{u}) :
    ∃ j, ∀ a, mem (cls V a) (ball V j) ≤ near V i a := by
  obtain ⟨j,h⟩ := near_refine V i
  refine ⟨j,fun a => ?_⟩
  rw [ball,coef]
  refine iSup_le fun c => ?_
  have e : beq (cls V a) (cls V c) ≤ near V j (c⁻¹ * a) :=
    (rs (decode le_rfl)).trans (iInf_le _ j)
  have g := (inf_le_inf (near_inv V j c).ge e).trans (h c⁻¹ (c⁻¹ * a))
  rwa [inv_inv,mul_inv_cancel_left] at g

def seq (n : ℕ) : Label.{u} := (levels_onto n).choose

theorem separates (V : Field.{u}) (x : W.{u}) :
    mem x (carrier V) ⊓ (⨅ n, mem x (ball V (seq n))) ≤ beq x (cls V 1) := by
  apply pieces (V := V) (x := x) inf_le_left
  intro a
  refine comp inf_le_right (encode (rs ?_))
  refine le_iInf fun i => ?_
  rw [inv_one,one_mul]
  obtain ⟨j,h⟩ := smaller V i
  have e : ball V (seq (levels j)) = ball V j := by
    apply congrArg (family V)
    funext a
    simp only [near,seq,(levels_onto (levels j)).choose_spec]
  have g := iInf_le (fun n => mem x (ball V (seq n))) (levels j)
  rw [e] at g
  exact (le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans g))).trans
    ((mem_congr_item _ _ _).trans (h a))

def tests (V : Field.{u}) : WTests.{u} where
  toWGroup := group V
  U := ball V
  identity i := top_unique (in_ball i (diag _ _) (near_one V i).ge)
  refine := by
    intro i
    obtain ⟨j,h⟩ := near_refine V i
    refine ⟨j,fun x y => ?_⟩
    rw [ball,coef,coef,iSup_inf_eq]
    refine iSup_le fun a => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun c => in_ball i (mul_eq
      (neg_eq (inf_le_left.trans (inf_le_right : _ ⊓ beq x (cls V a) ≤ _)))
      (inf_le_right.trans (inf_le_right : _ ⊓ beq y (cls V c) ≤ _))) ?_
    exact (inf_le_inf inf_le_left inf_le_left).trans (h a c)
  dense := by
    intro i
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp free_le.{u}
    refine ⟨fun a => cls V (Function.invFun e a),fun _ => member _ _,fun x => ?_⟩
    apply pieces (V := V) (x := x) le_rfl
    intro a
    refine le_iSup_of_le (e a) ?_
    simp only [Function.leftInverse_invFun e.injective a]
    refine in_ball i (mul_eq (neg_eq (diag _ (cls V a))) inf_le_right) ?_
    rw [inv_mul_cancel,near_one]
    exact le_top
  kind := Or.inl ⟨seq,separates V⟩

lemma swap (V : Field.{u}) (x y : W.{u}) : mem x (carrier V) ⊓ mem y (carrier V) ≤
    beq (times V x y) (times V y x) := by
  apply pieces (V := V) (x := x) inf_le_left
  intro a
  apply pieces (V := V) (x := y) (inf_le_left.trans inf_le_right)
  intro c
  refine comp (mul_eq (inf_le_left.trans inf_le_right) inf_le_right) (Ascent.flip ?_)
  rw [mul_comm]
  exact mul_eq inf_le_right (inf_le_left.trans inf_le_right)

end FixedCardinal.SectionHost.ZeroQuot
