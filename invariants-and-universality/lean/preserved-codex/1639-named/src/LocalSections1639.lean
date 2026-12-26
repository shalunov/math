import ReadArrow1639

/-! A genuine group of local sections for any valid named multiplication
graph. Sections are supported on the typing piece, with no condition on
the table outside that piece. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU1632
namespace IU1639.NamedGroup
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B] {p q r : B}

structure Fiber (κ : Cardinal.{u}) (B : Type u) [CompleteBooleanAlgebra B] where
  A : Table κ B
  p : B
  valid : p ≤ groupTest A
  inhabited : Nonempty (Slot κ)

namespace Fiber
variable (K : Fiber κ B)

structure Point where
  val : Slot κ → B
  typed : ∀ i, val i ≤ K.A.1 i
  small : ∀ i, val i ≤ K.p
  cover : K.p ≤ ⨆ i, val i
  single : ∀ i j, val i ⊓ val j ≤ bit B (i = j)

variable {K} {i j k : Slot κ}

theorem Point.only (x : K.Point) (hi : q ≤ x.val i) (hj : q ≤ x.val j) :
    q ≤ bit B (i = j) := (le_inf hi hj).trans (x.single _ _)

theorem Point.decide (x : K.Point) (hp : q ≤ K.p)
    (h : ∀ i s, s ≤ q → s ≤ x.val i → s ≤ r) : q ≤ r :=
  split_join (hp.trans x.cover) h

theorem Point.ext {x y : K.Point} (h : ∀ i, x.val i ≤ y.val i) : x = y := by
  have rev (i) : y.val i ≤ x.val i := by
    refine x.decide (y.small i) fun j s hs hj => ?_
    exact split_bit (y.only hs (hj.trans (h j))) fun he => he.symm ▸ hj
  have e := funext fun i => le_antisymm (h i) (rev i)
  cases x
  cases y
  congr

variable (K)
theorem select (F : Slot κ → B) (h : K.p ≤ ⨆ i, F i)
    (d : ∀ i, K.p ⊓ F i ≤ K.A.1 i) : ∃ x : K.Point, ∀ i, x.val i ≤ F i := by
  let : Nonempty (Slot κ) := K.inhabited
  obtain ⟨l,hl⟩ := Index.select _ h
  refine ⟨⟨fun i => K.p ⊓ l.piece i,fun i => (le_inf inf_le_left (hl i)).trans (d i),
    fun _ => inf_le_left,?_,?_⟩,hl⟩
  · rw [← inf_iSup_eq,l.total,inf_top_eq]
  · intro i j
    by_cases he : i = j
    · exact le_top.trans (bit_pos he).ge
    exact ((inf_le_inf inf_le_right inf_le_right).trans (l.apart he).le_bot).trans bot_le

theorem label (i : Slot κ) (hi : K.p ≤ K.A.1 i) : ∃ x : K.Point, K.p ≤ x.val i := by
  refine ⟨⟨fun j => K.p ⊓ bit B (i = j),?_,fun _ => inf_le_left,?_,?_⟩,?_⟩
  · intro j
    exact split_bit inf_le_right fun h : i = j => inf_le_left.trans (h ▸ hi)
  · exact le_iSup_of_le i (le_inf le_rfl (le_top.trans (bit_pos rfl).ge))
  · intro j k
    refine split_bit (inf_le_left.trans inf_le_right) fun h : i = j => ?_
    subst j
    exact inf_le_right.trans inf_le_right
  · exact le_inf le_rfl (le_top.trans (bit_pos rfl).ge)

theorem support {x y z : Slot κ} (hp : q ≤ K.p) (h : q ≤ K.A.2 (x,y,z)) :
    q ≤ K.A.1 x ⊓ K.A.1 y ⊓ K.A.1 z := by
  have ht := K.valid.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
  simp only [le_iInf_iff] at ht
  exact down (hp.trans (ht x y z)) h

theorem assoc {x y z a b c : Slot κ} (hp : q ≤ K.p)
    (hx : q ≤ K.A.2 (x,y,a)) (hy : q ≤ K.A.2 (y,z,b)) (hz : q ≤ K.A.2 (a,z,c)) :
    q ≤ K.A.2 (x,b,c) := by
  have ht := K.valid.trans inf_le_right
  simp only [le_iInf_iff] at ht
  exact down (hp.trans (ht x y z a b c)) (le_inf (le_inf hx hy) hz)

def unitAt (e : Slot κ) :=
  K.A.1 e ⊓ (⨅ x, K.A.1 x ⇨
    (K.A.2 (e,x,x) ⊓ K.A.2 (x,e,x) ⊓ (⨆ y, K.A.2 (y,x,e))))

theorem hasUnit : ∃ x : K.Point, ∀ e, x.val e ≤ K.unitAt e :=
  K.select K.unitAt (K.valid.trans (inf_le_left.trans inf_le_right))
    (fun _ => inf_le_right.trans inf_le_left)

theorem unit_spec {e : Slot κ} (he : q ≤ K.unitAt e) (hi : q ≤ K.A.1 i) :
    q ≤ K.A.2 (e,i,i) ⊓ K.A.2 (i,e,i) ⊓ (⨆ y, K.A.2 (y,i,e)) :=
  down (he.trans (inf_le_right.trans (iInf_le _ i))) hi

instance : One K.Point := ⟨K.hasUnit.choose⟩

theorem unit (e) : (1 : K.Point).val e ≤ K.unitAt e := K.hasUnit.choose_spec e

theorem hasMul (x y : K.Point) :
    ∃ z : K.Point, ∀ i j k, x.val i ⊓ y.val j ⊓ z.val k ≤ K.A.2 (i,j,k) := by
  let F (k) := ⨆ i, ⨆ j, x.val i ⊓ y.val j ⊓ K.A.2 (i,j,k)
  have full : K.p ≤ ⨆ k, F k := by
    refine x.decide le_rfl fun i _ hs hi => y.decide hs fun j s ht hj => ?_
    have hh := K.valid.trans (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
    simp only [le_iInf_iff] at hh
    have h := le_inf (ht.trans hi) hj
    have he := down ((ht.trans hs).trans (hh i j))
      (h.trans (inf_le_inf (x.typed _) (y.typed _)))
    exact split_join he fun k _ hr hk => le_iSup_of_le k
      (le_iSup_of_le i (le_iSup_of_le j (le_inf (hr.trans h) hk)))
  have supp (k) : K.p ⊓ F k ≤ K.A.1 k := by
    refine split_join (show K.p ⊓ F k ≤ F k from inf_le_right) fun i _ hi h =>
      split_join h fun j _ hj h' => ?_
    exact (K.support ((hj.trans hi).trans inf_le_left) (h'.trans inf_le_right)).trans inf_le_right
  obtain ⟨z,hz⟩ := K.select F full supp
  refine ⟨z,fun i j k => ?_⟩
  let w := x.val i ⊓ y.val j ⊓ z.val k
  refine split_join (show w ≤ F k from inf_le_right.trans (hz k)) fun a _ ha h =>
    split_join h fun b _ hb h' => ?_
  have ht := (hb.trans ha).trans inf_le_left
  have hx := x.only (ht.trans inf_le_left) (h'.trans (inf_le_left.trans inf_le_left))
  have hy := y.only (ht.trans inf_le_right) (h'.trans (inf_le_left.trans inf_le_right))
  refine split_bit hx fun ex => split_bit hy fun ey => ?_
  subst a b
  exact h'.trans inf_le_right

instance : Mul K.Point := ⟨fun x y => (K.hasMul x y).choose⟩

theorem product {x y : K.Point} (hi : q ≤ x.val i) (hj : q ≤ y.val j)
    (hk : q ≤ (x*y).val k) : q ≤ K.A.2 (i,j,k) :=
  (le_inf (le_inf hi hj) hk).trans ((K.hasMul x y).choose_spec _ _ _)

theorem evaluate {x y : K.Point} (hi : q ≤ x.val i) (hj : q ≤ y.val j)
    (hm : q ≤ K.A.2 (i,j,k)) : q ≤ (x*y).val k := by
  have hp := hi.trans (x.small i)
  refine (x*y).decide hp fun a _ hs ha => ?_
  have he := det ((hs.trans hp).trans K.valid) (hs.trans hm)
    (K.product (hs.trans hi) (hs.trans hj) ha)
  exact split_bit he fun eq => eq.symm ▸ ha

end Fiber
end IU1639.NamedGroup
