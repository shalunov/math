import ProductReals1639

/-! Restrict each bounded-stage named square to two colors and transport
the universal square, with its labels, into the final completion. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle

open IU1638
variable {B : Type} [CompleteBooleanAlgebra B] {P : Type} [Preorder P]

theorem colored_bit (y n : Tag) (hy : y ≠ n) (d : B) :
    ∃ t : Index B Tag, t.piece y = d := by
  classical
  let : Nonempty Tag := ⟨y⟩
  let C (i : Tag) := if i = y then d else if i = n then dᶜ else ⊥
  have htop : ⊤ ≤ ⨆ i, C i := by
    rw [← sup_compl_eq_top (x := d)]
    exact sup_le (le_iSup_of_le y (by simp [C])) (le_iSup_of_le n (by simp [C,hy.symm]))
  obtain ⟨t,ht⟩ := Index.select C htop
  have hc (i : Tag) : t.piece i ≤ C i := (top_inf_eq _).ge.trans (ht i)
  refine ⟨t,le_antisymm ((hc y).trans (by simp [C])) (split_at t ?_)⟩
  intro i
  by_cases e : i = y
  · rw [e]; exact inf_le_right
  have he : C i ≤ dᶜ := by simp [C,e]; split <;> simp
  exact (le_inf inf_le_left (inf_le_right.trans ((hc i).trans he))).trans
    (inf_compl_eq_bot.le.trans bot_le)

theorem stage_bits (hp : ColorSquare P Tag Tag) : BitSquare P Tag := by
  have : Nontrivial Tag := Cardinal.one_lt_iff_nontrivial.mp
    (by rw [mk_ord_toType]; exact one_lt_aleph0.trans_le second_regular.1)
  obtain ⟨y,n,hy⟩ := exists_pair_ne Tag
  obtain ⟨H,hH⟩ := hp
  refine ⟨fun i j => (H i j).piece y,fun A => ?_⟩
  choose t ht using fun x z => colored_bit y n hy (A x z)
  obtain ⟨f,g,hfg⟩ := hH t
  refine ⟨f,g,fun x z i j => ?_⟩
  rw [← ht x z]
  exact le_antisymm (le_inf inf_le_left
    (reverse_index (t := t x z) (u := H i j) (hfg x z i j) y))
    (le_inf inf_le_left (hfg x z i j y))

theorem bits_no (A : Index B Bitslot.{0}) : A.piece no ≤ (A.piece yes)ᶜ :=
  le_compl_iff_disjoint_right.mpr (A.apart (by decide : no ≠ yes))

theorem bit_read {M : Tag → Tag → B} {A : Named B 2 K Bitslot.{0}} {p : B}
    (f g : Tag → Index B Tag)
    (he : ∀ x y i j, (f x).piece i ⊓ (g y).piece j ⊓ M i j =
      (f x).piece i ⊓ (g y).piece j ⊓ (A (twoRecord x y)).piece yes) :
    Reads p (fun v => binaryName (M (v 0) (v 1))) A (twoRecord f g) := by
  rintro x t ⟨z⟩ q _ hq hz
  have hl : q ≤ (f (x 0)).piece (t 0) ⊓ (g (x 1)).piece (t 1) := le_inf (hq 0) (hq 1)
  have H := he (x 0) (x 1) (t 0) (t 1)
  rw [show twoRecord (x 0) (x 1) = x by funext i; fin_cases i <;> rfl] at H
  cases z
  · change q ≤ (M (t 0) (t 1))ᶜ
    apply le_compl_iff_disjoint_right.mpr
    exact disjoint_iff_inf_le.mpr
      ((le_inf ((le_inf (inf_le_left.trans hl) inf_le_right).trans
        (H.le.trans inf_le_right)) (inf_le_left.trans (hz.trans (bits_no _)))).trans
        inf_compl_eq_bot.le)
  exact (le_inf hl hz).trans (H.ge.trans inf_le_right)

theorem product_bits (h : GCH.{0}) {g : Gates} (a : First g) (p : All g.Full) :
    Budget p 2 K K Bitslot.{0} Delta := by
  have cc : IU1635.CC (g.Full × Columns) K := count_cc h a.chain _
  have hs : #Tag ≤ K := (mk_ord_toType _).le
  choose M hM using fun i => stage_bits (resources h a i).square
  let D (i : Stage K) (x y : Tag) := cutHom g.Full i (M i x y)
  refine ⟨Stage K,((mk_ord_toType _).trans succ_two).le,
    fun i t => binaryName (D i (t 0) (t 1)),fun A q hq _ => ?_⟩
  obtain ⟨i,hi⟩ := cut_array cc (slot_card_pair second_regular.1 hs hs)
    (fun v => (A (twoRecord v.1 v.2)).piece yes)
  obtain ⟨w,hw⟩ := hi i le_rfl
  obtain ⟨f,l,hfl⟩ := hM i (fun x y => w (x,y))
  let e := cutHom g.Full i
  refine ⟨i,_,q,hq,le_rfl,bit_read (imageIndex e ∘ f) (imageIndex e ∘ l) ?_⟩
  intro x y j k
  have H := congrArg e (hfl x y j k)
  have hxy : e (w (x,y)) = (A (twoRecord x y)).piece yes := congrFun hw (x,y)
  simp only [map_inf,hxy] at H
  exact H

end IU1639.NamedGroup.Successive
