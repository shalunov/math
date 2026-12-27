import ProductProbes1639

/-! No family on κ hosts can read the fresh matrix. Only the countable
sequence of probe labels is frozen. Row labels remain arbitrary. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle
variable {P Q : Type} [Preorder P] [Preorder Q] {X Y : Type}

open IU1637Cohen IU1638

theorem tail_rows (i : Stage K) : ∃ y : Tag ↪ Stage K, ∀ a, i ≤ y a := by
  have h : K < #(Set.Ici i) := by
    by_contra! hn
    have hc := (mk_union_le (Set.Iio i) (Set.Ici i)).trans
      ((add_le_add (initial_size i) hn).trans_eq (Cardinal.add_eq_self second_regular.aleph0_le))
    rw [Set.Iio_union_Ici,mk_univ,show #(Stage K) = Order.succ K from mk_ord_toType _] at hc
    exact (Order.lt_succ _).not_ge hc
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp ((mk_ord_toType _).trans_le h.le)
  exact ⟨⟨fun a => (e a).val,fun _ _ h => e.injective (Subtype.ext h)⟩,fun a => (e a).property⟩

theorem fresh_bit (q : Columns) (y : Stage K) : ∃ n, (y,n) ∉ dom q := by
  by_contra! hn
  let f (n : Slot ℵ₀) : dom q := ⟨(y,n),hn n⟩
  have hi : Function.Injective f := fun _ _ e => congrArg (fun w => w.val.2) e
  exact q.small.not_ge ((mk_ord_toType _).symm.trans_le (mk_le_of_injective hi))

theorem impossible {i : Stage K} (cl : SparseSpectrum.ClosedBelow ℵ₁ P)
    (H : Named (All P) 2 K Bitslot.{0})
    (hc : ∀ a b, ∃ w : Cut P i, cutHom P i w = (H (twoRecord a b)).piece yes)
    (y : Tag ↪ Stage K) (hy : ∀ a, i ≤ y a)
    (v : Slot ℵ₀ → Tag) (D : Tag × Tag → All P) (hD : ∀ a n, D (a,v n) = probe P (y a) n)
    {s : All P} (hs : ⊥ < s) (f : IU1638.Labels (All P) 2 K K)
    (hf : Reads s H (fun z => binaryName (D (z 0,z 1))) f) : False := by
  let : Nonempty Tag := ⟨zeroSlot second_regular.aleph0_le⟩
  obtain ⟨⟨p,q⟩,hp⟩ := basic_below hs
  obtain ⟨e⟩ := Cardinal.eq.mp (mk_nat.trans (mk_ord_toType (ℵ₀ : Cardinal.{0})).symm)
  have cc : Ccc Columns := chainCondition isRegular_aleph0 (powerlt_aleph0 le_rfl).le
  obtain ⟨a,ha,u,hu⟩ := freeze_sequence cl cc (fun n => f 1 (v (e n))) p
  obtain ⟨S,hS,hclear⟩ := clear_column u
  have hout : ∃ x, y x ∉ S := by
    by_contra! hsub
    have hb := (mk_le_mk_of_subset (show Set.range y ⊆ S from by
      rintro _ ⟨w,rfl⟩;exact hsub w)).trans hS
    rw [mk_range_eq _ y.injective,show #Tag = K from mk_ord_toType _] at hb
    exact (aleph0_lt_aleph_one.trans first_lt_second).not_ge hb
  obtain ⟨x,hx⟩ := hout
  obtain ⟨z,hz,b,hb⟩ := condition_choose
    (show condition (a,q) ≤ ⨆ b, (f 0 x).piece b from le_top.trans (f 0 x).total.ge)
  obtain ⟨n,hn⟩ := fresh_bit z.2 (y x)
  obtain ⟨r,hr,hfresh,j,hj⟩ := hclear _ hx z.2 n hn (e.symm n)
  have hle : condition (z.1,r) ≤ condition z := condition_mono ⟨le_rfl,hr⟩
  have hprobe := hu (e.symm n) j
  rw [e.apply_symm_apply] at hprobe
  have hcol : condition (z.1,r) ≤ (f 1 (v n)).piece j :=
    (le_inf (((left P Columns).hit _ (z.1,r)).mpr (condition_mono hz.1))
      (((right P Columns).hit _ (z.1,r)).mpr hj)).trans hprobe
  have hs' : condition (z.1,r) ≤ s := hle.trans ((condition_mono hz).trans
    ((condition_mono (show (a,q) ≤ (p,q) from ⟨ha,le_rfl⟩)).trans hp))
  have hbase := le_inf (le_inf hs' (hle.trans hb)) hcol
  obtain ⟨w,hw⟩ := hc b j
  have he := pairDecisions (D := D) hf x (v n) b j
  rw [hD,← hw] at he
  exact flip_probe (hy x) w z.1 r n hfresh ((inf_le_inf_right _ hbase).trans he.1)
    ((inf_le_inf_right _ hbase).trans he.2)

theorem binary_budget (cl : SparseSpectrum.ClosedBelow ℵ₁ P)
    (hc : IU1635.CC (P × Columns) K) {p : All P} (hp : ⊥ < p)
    {τ : Cardinal.{0}} (hb : Budget p 2 K K Bitslot.{0} τ) : Order.succ K ≤ τ := by
  classical
  obtain ⟨J,hJ,H,hcov⟩ := hb
  apply Order.succ_le_iff.mpr
  by_contra! ht
  have hk := second_regular.{0}.aleph0_le
  have hs : #Tag ≤ K := (mk_ord_toType _).le
  have hsz := slot_card_pair hk (hJ.trans ht) (slot_card_pair hk hs hs)
  obtain ⟨i,hi⟩ := cut_array hc hsz (fun x =>
    (H x.1 (twoRecord x.2.1 x.2.2)).piece yes)
  obtain ⟨w,hw⟩ := hi i le_rfl
  obtain ⟨y,hy⟩ := tail_rows i
  let v : Slot ℵ₀ ↪ Tag := toOrdinalSlots ((mk_ord_toType _).trans_le hk)
  let : Nonempty (Slot ℵ₀) := ⟨zeroSlot le_rfl⟩
  let D (z : Tag × Tag) := probe P (y z.1) (Function.invFun v z.2)
  obtain ⟨j,f,s,hsp,_,hf⟩ := hcov (fun z => binaryName (D (z 0,z 1))) p hp le_rfl
  refine impossible cl (H j) (fun a b => ⟨w (j,a,b),congrFun hw (j,a,b)⟩)
    y hy v D ?_ hsp f hf
  intro a n
  unfold D
  rw [Function.leftInverse_invFun v.injective]

end IU1639.NamedGroup.Successive
