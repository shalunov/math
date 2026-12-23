module
public import JointGroupsNaturalTailExact

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root IU.ValencyUpper
noncomputable section

/-- All the cofinality tests use a single product member, also after restriction. -/
theorem product_cofinal_restrict {I L : Type u} {A : I → Type u}
    (R : ∀ i, A i → A i → Prop) (e : L ↪ I) (default : ∀ i, A i)
    (q : Cardinal.{u}) :
    CofinalAt (fun (x y : ∀ i, A i) => ∀ i, R i (x i) (y i)) q →
      CofinalAt (fun (x y : ∀ j, A (e j)) => ∀ j, R (e j) (x j) (y j)) q := by
  classical
  let request (a : ∀ j, A (e j)) (i : I) : A i :=
    if h : ∃ j, e j = i then h.choose_spec ▸ a h.choose else default i
  refine cofinalAt_of_coding request (fun B j => B (e j)) ?_ q
  intro a B h j
  have hj : ∃ k, e k = e j := ⟨j,rfl⟩
  have ha : request a (e j) = a j := by
    have he := e.injective hj.choose_spec
    unfold request
    rw [dite_eq_left hj]
    have aux (k : L) (hk : k = j) (hj' : e k = e j) : hj' ▸ a k = a j := by
      subst k
      rfl
    exact aux _ he _
  exact ha ▸ h (e j)

def shiftNatural (m n : ℕ) : ULift.{u} ℕ ↪ ULift.{u} ℕ :=
  ⟨fun i => ULift.up ((n-m)+i.down),fun _ _ h =>
    ULift.ext (Nat.add_left_cancel (congrArg ULift.down h))⟩

theorem tailScale_shift {m n : ℕ} (hmn : m ≤ n) (i : ULift.{u} ℕ) :
    tailScale n i = tailScale m (shiftNatural m n i) := by
  change Order.succ^[n+i.down] (ℵ₀ : Cardinal.{u}) = Order.succ^[m+((n-m)+i.down)] ℵ₀
  rw [← Nat.add_assoc,Nat.add_sub_of_le hmn]

abbrev graphBudget (m : ℕ) (q : Cardinal.{u}) :=
  CofinalAt (fun (A B : Tuple (tailScale m)) => ∀ i, A i ≤ B i) q

theorem graphBudget_at (m : ℕ) (hm : 1 ≤ m) (q : Cardinal.{u}) :
    graphBudget m q ↔ Order.cof (OrdinaryWrhoTuple Komega.{u} (ladderCard ℵ₀ m)) ≤ q :=
  (graphProduct_reindex (naturalSuccessorTail m hm) (naturalSuccessorTail_scale m hm) q).trans
    (orderCof_le_iff_cofinalAt q).symm

theorem graphBudget_existsFromMin {m : ℕ} {q : Cardinal.{u}}
    (h : ordinaryWrhoTailMinimum Komega.{u} ≤ q) :
    ∃ n ≥ max 1 m, graphBudget n q := by
  have hκ : Komega.{u}.IsSingular := Cardinal.isSingular_aleph_omega0
  obtain ⟨k,hk⟩ := ordinaryWrhoTailMinimum_attained _ hκ.pos
  obtain ⟨i,hi⟩ := exists_lt_of_lt_ciSup' (k.property.trans_le
    (wrho_ladder_at_omega : (⨆ j : ULift.{u} ℕ, ladderCard (ℵ₀ : Cardinal.{u}) j.down) = Komega.{u}).ge)
  let n := max i.down (max 1 m)
  have hmn : max 1 m ≤ n := le_max_right _ _
  have hm : 1 ≤ n := (le_max_left _ _).trans hmn
  refine ⟨n,hmn,(graphBudget_at n hm q).mpr ?_⟩
  have hk' : k.val ≤ ladderCard (ℵ₀ : Cardinal.{u}) n :=
    hi.le.trans ((ladderCard_strictMono (ℵ₀ : Cardinal.{u})).monotone (le_max_left _ _))
  have h0 := (orderCof_le_iff_cofinalAt q).mp (hk.trans_le h)
  exact (orderCof_le_iff_cofinalAt q).mpr (ordinaryWrhoTail_cover_restrict hk' h0)

theorem graphBudget_dominates_min {m : ℕ} (hm : 1 ≤ m) {q : Cardinal.{u}}
    (h : graphBudget m q) : ordinaryWrhoTailMinimum Komega.{u} ≤ q := by
  have hlt : ladderCard (ℵ₀ : Cardinal.{u}) m < Komega.{u} := by
    simpa only [ladderCard,tailScale,finiteSuccessorTail,show (ULift.up 0 : ULift.{u} ℕ).down = 0
      from rfl,Nat.add_zero] using (tailScale_lt m (ULift.up 0))
  exact (ciInf_le (OrderBot.bddBelow _) (⟨ladderCard ℵ₀ m,hlt⟩ : Set.Iio (Komega.{u}))).trans
    ((graphBudget_at m hm q).mp h)

theorem late_real_budget (Z : Type u) (hZ : Cardinal.mk Z = (2 : Cardinal.{u}) ^ ℵ₀) :
    ∃ m ≥ 1, ∀ n ≥ m, ∀ q,
      SetCover emptyExceptions (fun _ => Z) (tailScale n) (tailScale n) q ↔
        GlobalSubsetCover Z Komega.{u} Komega.{u} q := by
  obtain ⟨m,hm,h⟩ := finite_successor_reals_eventual ℵ₀ Komega Komega Z le_rfl hZ
    le_rfl wrho_ladder_at_omega
  have hk : ℵ₀ ≤ Komega.{u} := Cardinal.isSingular_aleph_omega0.aleph0_le
  have hi : Cardinal.mk (ULift.{u} ℕ) ≤ Komega.{u} := by simpa only [Cardinal.mk_uLift,Cardinal.mk_nat,Cardinal.lift_aleph0] using hk
  refine ⟨m,hm,fun n hn q => ?_⟩
  exact (emptyJoint_cover_iff _ q).trans
    ((independent_const_menu_iff hk hi (fun i => (tailScale_lt n i).le)).trans (h n hn q))

#print axioms graphBudget_existsFromMin
#print axioms graphBudget_dominates_min
#print axioms late_real_budget
end
end IU.Root.Ch17.JointGroups
