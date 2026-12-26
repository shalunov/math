import LeadingRows1639
import FinitePieces1639

/-! Local direct sums of cyclic groups at each positive denominator. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632
namespace IU1639.NamedGroup.Middle
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B] {p q r : B}
variable {A : B → AddSubgroup (SmallDivisible κ)}
  {S T : Set (B × SmallDivisible κ)} {x y : SmallDivisible κ} {n : ℕ} {i : Slot κ}

theorem leading_indep (hs : Legal (torsion A n) S) (hi : Indep S) (ht : Rows A n T) :
    Indep (S ∪ T) := by
  classical
  apply finite_test
  intro F
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    intro hf
    rcases F.eq_empty_or_nonempty with rfl|hne
    · simpa
    obtain ⟨a,ha⟩ := hne
    let slot (a : B × SmallDivisible κ) := if h : a ∈ T then
      (ht.exists_pivot a h).choose else (ht.exists_pivot _ (hf ha)).choose
    have good (z) (hz : z ∈ F) : Pivot A n (slot z) z := by
      rw [show slot z = _ from dite_eq_left (show z ∈ T from hf hz)]
      exact (ht.exists_pivot _ (hf hz)).choose_spec
    obtain ⟨⟨b,w⟩,hw,hm⟩ := Finset.exists_max_image F slot ⟨a,ha⟩
    let i := slot (b,w)
    have hv := good _ hw
    have he := ih (F.erase (b,w)) (Finset.erase_ssubset hw) (fun _ h =>
      hf (Finset.mem_of_mem_erase h))
    have eq : S ∪ ↑F = insert (b,w) (S ∪ ↑(F.erase (b,w))) := by
      rw [← Set.union_insert,← Finset.coe_insert,Finset.insert_erase hw]
    rw [eq]
    apply independent_insert he
    intro r hr hb k hk
    have h0 : (n • (k • w)) i = 0 := by
      generalize k • w = v at hk ⊢
      induction hk using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨c,hu,hc⟩ := hx
        rcases hu with h|h
        · rw [mem_killedBy.mp (hs _ h).2.2,Finsupp.zero_apply]
        have ⟨hne,hx'⟩ := Finset.mem_erase.mp h
        have hu := good _ hx'
        have lt : slot (c,x) < i := lt_of_le_of_ne (hm _ hx') fun ee =>
          hne (ht.apart _ (hf hx') _ (hf hw) i (ee ▸ hu) hv (hr.trans_le (le_inf hc hb)))
        exact hu.top.1 i lt
      | zero => rw [smul_zero,Finsupp.zero_apply]
      | neg _ _ ih => rw [smul_neg,Finsupp.neg_apply,ih,neg_zero]
      | add _ _ _ _ ih jh => rw [smul_add,Finsupp.add_apply,ih,jh,add_zero]
    obtain ⟨d,hd,hl,-⟩ := hv.2.2
    have hl' : (n • w) i = integerAtom d := hl.2
    rw [smul_comm n,Finsupp.smul_apply k,hl',← map_zsmul,zero_coeff,zsmul_eq_mul,
      Int.cast_id] at h0
    rw [(mul_eq_zero.mp h0).resolve_right (Int.natCast_ne_zero.mpr hd.ne'),zero_smul]

theorem coordinates (ha : Antitone A) (n : ℕ) (hn : 0 < n) :
    ∃ S, Legal (level A n) S ∧ Indep S ∧ Total (level A n) S := by
  have h : Antitone (torsion A n) := fun _ _ e => inf_le_inf_right _ (ha e)
  obtain ⟨S,hl,hi,hc⟩ := bounded_coordinates h hn (fun _ _ he => mem_killedBy.mp he.2)
  obtain ⟨T,hT⟩ := max_rows A n
  refine ⟨S ∪ T,?_,leading_indep hl hi hT.1,basis_covers ha hT hc⟩
  rintro z (hz|hz)
  · exact ⟨(hl _ hz).1,level_mem.mpr ⟨(hl _ hz).2.1,by
      rw [mem_killedBy.mp (hl _ hz).2.2]
      exact AddSubgroup.zero_mem _⟩⟩
  obtain ⟨i,hp⟩ := hT.1.exists_pivot _ hz
  exact ⟨hp.1,hp.2.1⟩

end IU1639.NamedGroup.Middle
