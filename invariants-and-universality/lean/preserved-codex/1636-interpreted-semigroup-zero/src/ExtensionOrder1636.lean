import ExtensionMaps1636

/-! The index order used in finite cylinder tests is isomorphic
inside the extension to the membership order on its least inductive set. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name IU1632 IU1633
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A) {p : A}

theorem num_list : Listing (omegaName A) num := by
  refine ⟨fun x => ?_,fun _ _ ne => num_ne ne⟩
  change (⨆ i : NatIndex, ⊤ ⊓ beq x (num i.down)) = _
  simp only [top_inf_eq]
  exact le_antisymm (iSup_le fun i => le_iSup (fun n => beq x (num n)) i.down)
    (iSup_le fun i => le_iSup (fun j : NatIndex => beq x (num j.down)) (ULift.up i))

theorem finite_list : Listing (listName vn : Name A) vn := by
  refine ⟨fun x => list_mem x vn,fun i j ne => ?_⟩
  apply le_bot_iff.mp
  apply (transN (revN (finite_name i)) (transN le_rfl (finite_name j))).trans
  rw [oname,oname,check_beq,le_bot_iff,ite_eq_right]
  exact fun e => ne (Nat.cast_injective (R := Ordinal) (ordPreset_inj e))

theorem num_out {i j : ℕ} (h : ¬ i < j) :
    mem (pair (num i) (num j)) (ltName A) ≤ ⊥ := by
  rw [ltName,list_mem]
  refine iSup_le fun k => ?_
  rw [canonicalPair_beq_eq]
  by_cases hi : i = k.val.1
  · have hj : j ≠ k.val.2 := by intro he;apply h;rw [hi,he];exact k.property
    exact inf_le_right.trans (num_ne hj).le
  · exact inf_le_left.trans (num_ne hi).le

theorem order_at {x y a b : Name A}
    (hx : p ≤ mem (pair x a) (zipName num vn))
    (hy : p ≤ mem (pair y b) (zipName num vn)) :
    p ⊓ mem (pair x y) (ltName A) = p ⊓ mem a b := by
  apply le_antisymm
  · refine le_inf inf_le_left (zip_reduce (inf_le_left.trans hx) fun i _ hi ex ea =>
      zip_reduce (hi.trans (inf_le_left.trans hy)) fun j _ hj ey eb => ?_)
    by_cases h : i < j
    · exact member (revN (transN (hj.trans ea) (finite_name i)))
        (member' (revN (transN eb (finite_name j))) (ord_in (Nat.cast_lt.mpr h)))
    · exact (member (paired (hj.trans ex) ey) (hj.trans (hi.trans inf_le_right))).trans
        ((num_out h).trans bot_le)
  · refine le_inf inf_le_left (zip_reduce (inf_le_left.trans hx) fun i _ hi ex ea =>
      zip_reduce (hi.trans (inf_le_left.trans hy)) fun j _ hj ey eb => ?_)
    by_cases h : i < j
    · exact member (revN (paired (hj.trans ex) ey)) (before_num h)
    · exact (member (transN (hj.trans ea) (finite_name i))
        (member' (transN eb (finite_name j)) (hj.trans (hi.trans inf_le_right)))).trans
        ((ord_out (fun hl => h (Nat.cast_lt.mp hl))).trans bot_le)

def NaturalOrder (U : Ultra A) := ∃ G, Surj G (naturals U) (omega U) ∧ Inj G (naturals U) (omega U) ∧
  ∀ x y a b, Edge G x a → Edge G y b → (before x y ↔ a ∈ b)

theorem natural_order : NaturalOrder U := by
  obtain ⟨f,g⟩ := zip_iso U num_list finite_list
  refine ⟨_,f,g,fun x y a b hx hy => ?_⟩
  obtain ⟨x,rfl⟩ := onto U x
  obtain ⟨y,rfl⟩ := onto U y
  obtain ⟨a,rfl⟩ := onto U a
  obtain ⟨b,rfl⟩ := onto U b
  rw [edge_obj] at hx hy
  have e := order_at (inf_le_left (b := mem (pair y b) (zipName num vn))
    (a := mem (pair x a) (zipName num vn))) inf_le_right
  rw [before,edge_obj,mem_obj]
  exact ⟨fun h => U.up (e.le.trans inf_le_right) (U.meet (U.meet hx hy) h),
    fun h => U.up (e.ge.trans inf_le_right) (U.meet (U.meet hx hy) h)⟩
end IU.Model1636.Extension
