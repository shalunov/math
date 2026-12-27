import ProductMinima1639

/-! Exact truth values for the three prices of both host classes,
including arbitrary names for sets of hosts and new equations. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle

variable {g : Gates}

theorem comparisons (h : GCH.{0}) (a : First g) : Comparisons K Theta (All g.Full) := by
  have cc : IU1635.CC (g.Full × Columns) K := count_cc h a.chain _
  obtain ⟨L,_,r,_⟩ := product_ladders h a
  have hs := separated_mapped (fstB g.Full Columns) (signed_branches a.powers.1)
  intro p V
  have u := last_upper h a p (readLaws V)
  refine ⟨u, fun _ _ hf => ⟨fun hp => pos_budget second_regular.1 hp hf,
    fun hn => middle_lower a.fusion cc hn hf⟩,
    fun hp ha t => exact_first second_regular.1 hp ha t, fun hn t => ?_⟩
  obtain ⟨J,F,hJ,hg,hm,hf⟩ := u
  have hl : IsLeast {q | Family t p K (readLaws V) q} Theta :=
    ⟨⟨J,F,hJ,hg,fun _ => hm rfl,hf⟩,fun _ hx => last_lower r (thin_of_cc cc) hs hn hx⟩
  exact ⟨hl,hl.csInf_eq⟩

theorem product_truth (h : GCH.{0}) (a : First g) :
    Prices K Delta Theta (All g.Full) ∧ ThreeTruth K Delta Theta (All g.Full) := by
  have hc := comparisons h a
  have hk := second_regular.{0}.aleph0_le
  have hs := (product_preserves h a).1
  have ht := hc.sets hk (hs _ (parameters h).big)
  have mid (p : All g.Full) (V : Name (All g.Full)) (t : Bool)
      (hn : ⊥ < p ⊓ nonabelian K (readLaws V)) (he : p ⊓ failsTwo K (readLaws V) = ⊥) :
      IsLeast {q | Family t p K (readLaws V) q} (Order.succ K) :=
    ⟨(congrArg (Family t p K (readLaws V)) succ_two).mpr
      ((host_list h a (readLaws V)).upper he t), fun q hf => ((hc p V).2.1 t q hf).2 hn⟩
  have eq : Order.succ K = Delta := succ_two
  rw [← eq]
  constructor
  · intro p hp V t
    exact ⟨fun ha => attained hk hp ((hc p V).2.2.1 hp ha t).1,
      fun hn he => attained hk hp (mid p V t hn he),
      fun hn => attained hk hp ((hc p V).2.2.2 hn t).1⟩
  apply whole_truth hk succK_lt ht
  intro V t
  apply Wleast_of_local hk (hs _ (hk.trans (Order.le_succ _)))
  intro p hp he
  exact mid p V t (hp.trans_le (le_inf le_rfl (he.trans inf_le_left)))
    (disjoint_iff.mp (le_compl_iff_disjoint_right.mp (he.trans inf_le_right)))

end IU1639.NamedGroup.Successive
