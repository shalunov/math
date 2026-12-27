import WTests1796

/-! Lift a group with arbitrary Boolean test coefficients to a named carrier.
The operations on new elements are the mixtures of all ground branches. -/
noncomputable section
namespace FixedCardinal.SectionHost.Ascent
open EastonBV EastonBV.Name IU1632
universe u
variable {A : Type u} {b : C.{u}} {x y z t : W.{u}}

def key (a : A) : W.{u} := check (Raw.label a)
def bank (u : A → C.{u}) : W.{u} := .sup A key u
def space (A : Type u) : W.{u} := bank (fun _ : A => ⊤)

theorem get (a : A) (u : A → C.{u}) : mem (key a) (bank u) = u a :=
  ground_indicator_read Raw.label Raw.label_inj u a

theorem key_mem (a : A) : mem (key a) (space A) = ⊤ := get _ _

theorem loc (u : A → C.{u}) (x : W.{u}) :
    mem x (bank u) = ⨆ a, u a ⊓ beq x (key a) := rfl

theorem casesOn {r : C.{u}} (h : b ≤ mem x (space A))
    (f : ∀ a : A, b ⊓ beq x (key a) ≤ r) : b ≤ r := by
  rw [space,loc] at h
  simp only [top_inf_eq] at h
  apply (le_inf le_rfl h).trans
  rw [inf_iSup_eq]
  exact iSup_le f

lemma flip (h : b ≤ beq x y) : b ≤ beq y x := h.trans_eq (beq_symm _ _)
lemma comp (h : b ≤ beq x y) (g : b ≤ beq y z) : b ≤ beq x z :=
  (le_inf h g).trans (beq_trans _ _ _)
lemma diag (b : C.{u}) (x : W.{u}) : b ≤ beq x x := le_top.trans (beq_refl x).ge

theorem dis (x : W.{u}) {a c : A} (ne : a ≠ c) :
    Disjoint (beq x (key a)) (beq x (key c)) := by
  classical
  rw [disjoint_iff_inf_le,beq_symm x (key a)]
  apply (beq_trans _ _ _).trans
  unfold key
  rw [check_beq,ite_eq_right (fun h => ne (Raw.label_inj _ _ h))]

lemma local_mem {a : A} (h : b ≤ beq x (key (A := A) a)) (u : A → C.{u}) :
    b ⊓ mem x (bank u) = b ⊓ u a := by
  rw [← get a u]
  exact le_antisymm (le_inf inf_le_left ((inf_le_inf_right _ h).trans (mem_congr_item _ _ _)))
    (le_inf inf_le_left ((inf_le_inf_right _ (flip h)).trans (mem_congr_item _ _ _)))

theorem mix_congr {f g : A → C.{u}} (v : A → W.{u})
    (h : ∀ i, b ⊓ f i = b ⊓ g i) : b ≤ beq (mix f v) (mix g v) := by
  apply ext_le <;> intro a <;> rw [mem_mix,mem_mix,inf_iSup_eq] <;>
    refine iSup_mono fun i => ?_
  · rw [← inf_assoc,h]; exact inf_le_inf_right _ inf_le_right
  · rw [← inf_assoc,← h]; exact inf_le_inf_right _ inf_le_right

lemma piece (h : b ≤ beq x y) (u : W.{u}) : b ⊓ beq x u = b ⊓ beq y u :=
  le_antisymm (le_inf inf_le_left (comp (inf_le_left.trans (flip h)) inf_le_right))
    (le_inf inf_le_left (comp (inf_le_left.trans h) inf_le_right))

variable (A) [Group A]
def minus (x : W.{u}) : W.{u} := mix (fun i : A => beq x (key i)) (fun i => key i⁻¹)
def times (x y : W.{u}) : W.{u} :=
  mix (fun i : A × A => beq x (key i.1) ⊓ beq y (key i.2)) (fun i => key (i.1 * i.2))
variable {A}

theorem negAt {a : A} (h : b ≤ beq x (key a)) : b ≤ beq (minus A x) (key a⁻¹) :=
  h.trans (mix_at (fun i : A => beq x (key i)) (fun i => key i⁻¹)
    (fun _ _ he => dis x he) a)

theorem mulAt {a c : A} (h : b ≤ beq x (key a)) (g : b ≤ beq y (key c)) :
    b ≤ beq (times A x y) (key (a*c)) := by
  refine (le_inf h g).trans (mix_at (fun i : A × A => beq x (key i.1) ⊓ beq y (key i.2))
    (fun i => key (i.1 * i.2)) ?_ (a,c))
  intro i j he
  by_cases d : i.1 = j.1
  · exact (dis y (show i.2 ≠ j.2 from fun e => he (Prod.ext d e))).mono inf_le_right inf_le_right
  · exact (dis x d).mono inf_le_left inf_le_left

omit [Group A] in
theorem inSpace {a : A} (h : b ≤ beq x (key a)) : b ≤ mem x (space A) :=
  (le_inf (flip h) (le_top.trans (key_mem a).ge)).trans (mem_congr_item _ _ _)

def liftGroup (A : Type u) [Group A] : WGroup.{u} where
  carrier := space A
  unit := key (1 : A)
  prod := times A
  inv := minus A
  one := key_mem _
  closed := by
    intro x y
    apply casesOn (A := A) (x := x) inf_le_left
    intro a
    apply casesOn (A := A) (x := y) (inf_le_left.trans inf_le_right)
    intro c
    exact inSpace (mulAt (inf_le_left.trans (inf_le_right : _ ⊓ beq x (key a) ≤ _))
      (inf_le_right : _ ⊓ beq y (key c) ≤ _))
  iclosed := by
    intro x
    exact casesOn le_rfl fun a => inSpace (negAt (inf_le_right : _ ⊓ beq x (key a) ≤ _))
  cong := by
    intro x y z w
    refine mix_congr _ fun i => ?_
    rw [← inf_assoc,piece inf_le_left,inf_right_comm,piece inf_le_right,inf_right_comm,inf_assoc]
  icong := fun _ _ => mix_congr _ (fun _ => piece le_rfl _)
  assoc := by
    intro x y z
    apply casesOn (A := A) (x := x) (inf_le_left.trans inf_le_left)
    intro a
    apply casesOn (A := A) (x := y) (inf_le_left.trans (inf_le_left.trans inf_le_right))
    intro c
    apply casesOn (A := A) (x := z) (inf_le_left.trans (inf_le_left.trans inf_le_right))
    intro d
    let p := ((mem x (space A) ⊓ mem y (space A) ⊓ mem z (space A)) ⊓ beq x (key a) ⊓
      beq y (key c)) ⊓ beq z (key d)
    have ha : p ≤ beq x (key a) := inf_le_left.trans (inf_le_left.trans inf_le_right)
    have hc : p ≤ beq y (key c) := inf_le_left.trans inf_le_right
    have hd : p ≤ beq z (key d) := inf_le_right
    have e := mulAt (mulAt ha hc) hd
    rw [mul_assoc] at e
    exact comp e (flip (mulAt ha (mulAt hc hd)))
  left := by
    intro x
    apply casesOn le_rfl
    intro a
    have e := mulAt (diag (mem x (space A) ⊓ beq x (key a)) (key (1:A)))
      (inf_le_right : _ ≤ beq x (key a))
    rw [one_mul] at e
    exact comp e (flip inf_le_right)
  right := by
    intro x
    apply casesOn le_rfl
    intro a
    have e := mulAt (inf_le_right : _ ≤ beq x (key a))
      (diag (mem x (space A) ⊓ beq x (key a)) (key (1:A)))
    rw [mul_one] at e
    exact comp e (flip inf_le_right)
  cancel := by
    intro x
    apply casesOn le_rfl
    intro a
    have e : mem x (space A) ⊓ beq x (key a) ≤ beq x (key a) := inf_le_right
    simpa only [inv_mul_cancel] using mulAt (negAt e) e

end FixedCardinal.SectionHost.Ascent
