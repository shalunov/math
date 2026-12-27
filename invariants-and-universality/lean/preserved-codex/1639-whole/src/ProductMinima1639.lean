import BothPatterns1639

/-! The middle obstruction now uses the binary lower bound in the product itself.
The last upper bound counts all multiplication predicates there. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle

open IU1631
variable {P : Type} [Preorder P] {p : All P} {V : ℕ → All P} {t : Bool} {τ : Cardinal.{0}}

theorem middle_lower (cl : SparseSpectrum.ClosedBelow ℵ₁ P) (cc : IU1635.CC (P × Columns) K)
    (hn : ⊥ < p ⊓ nonabelian K V) (hf : Family t p K V τ) : Order.succ K ≤ τ := by
  have hk := second_regular.{0}.aleph0_le
  unfold nonabelian at hn
  obtain ⟨D,hD⟩ := positivePiece hn inf_le_right
  obtain ⟨i,hi⟩ := positivePiece hD (inf_le_right.trans inf_le_right)
  obtain ⟨j,hj⟩ := positivePiece hi inf_le_right
  generalize hs : _ ⊓ (D.1 i ⊓ D.1 j ⊓ (central D i j)ᶜ) = s at hj
  have lo : s ≤ p := hs ▸ (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
  have hm : s ≤ modelTest V D := hs ▸ (inf_le_left.trans (inf_le_left.trans (inf_le_right.trans inf_le_left)))
  let X : Fiber K (All P) := ⟨D,s,hm.trans inf_le_left,slot_nonempty hk⟩
  have ha : s ≤ D.1 i ⊓ D.1 j ⊓ (central D i j)ᶜ := hs ▸ inf_le_right
  obtain ⟨x,hx⟩ := X.label i (ha.trans (inf_le_left.trans inf_le_left))
  obtain ⟨y,hy⟩ := X.label j (ha.trans (inf_le_left.trans inf_le_right))
  refine binary_budget cl cc hj (graph_budget hk (X.models hm) x y ?_
    (hf.restrict lo))
  apply bot_unique
  have hxy := (X.commute (inf_le_left.trans hx) (inf_le_left.trans hy)).mpr
    (show s ⊓ X.congruence.eq (x*y) (y*x) ≤ X.congruence.eq (x*y) (y*x) from inf_le_right)
  exact (le_inf hxy (inf_le_left.trans (ha.trans inf_le_right))).trans_eq inf_compl_eq_bot

theorem succK_lt : Order.succ K < Theta := by
  unfold K
  rw [succ_two]
  exact (Order.lt_succ _).trans_eq succ_three

theorem full_size (h : GCH.{0}) {g : Gates} (a : First g) :
    Result (All g.Full) Theta := by
  let : Nonempty (g.Full × Columns) := ⟨(a.live.some,IU1637Cohen.blank le_rfl)⟩
  exact count_theta h (count_cc h a.chain _) (IU1635.prod_bound (parameters h).big a.bound
    ((add_size (second_regular.aleph0_le.trans (Order.le_succ _))).trans succK_lt.le))

theorem large_names (h : GCH.{0}) {g : Gates} (a : First g) {X : Type}
    (hx : #X ≤ K) : #(X → All g.Full) ≤ Theta := by
  rw [mk_arrow,lift_id,lift_id]
  exact (power_le_power_right (full_size h a).size).trans ((power_le_power_left (Cardinal.one_le_iff_ne_zero.mp
    (one_le_aleph0.trans (parameters h).big)) hx).trans_eq (parameters h).power)

theorem last_upper (h : GCH.{0}) {g : Gates} (a : First g)
    (p : All g.Full) (V : ℕ → All g.Full) : Family true p K V Theta := by
  let : Nontrivial (All g.Full) := completion_nontrivial (a.live.some,IU1637Cohen.blank le_rfl)
  obtain ⟨v,hv⟩ := separated_mapped (fstB g.Full Columns) (signed_branches a.powers.2)
  have he : #(Slot K → All g.Full) = Theta := by
    refine le_antisymm (large_names h a (mk_ord_toType _).le) ?_
    have hinj : Function.Injective v := by
      intro i j e
      by_contra hn
      have he := hv i j hn
      rw [e] at he
      simp [finalSameBits,LockedRows.biimp] at he
    exact (mk_ord_toType _).ge.trans (mk_le_of_injective hinj)
  have hs := table_count second_regular.aleph0_le (parameters h).big he
  exact (congrArg (Family true p K V) hs).mp (all_tables second_regular.aleph0_le p V)

end IU1639.NamedGroup.Successive
