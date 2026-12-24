import IUMarkedFreezeChartFusionStock
import E0Category
import TauKU
import IUAnalyticBairePullback

namespace InvariantsUniversality.MarkedFreeze

open Set Function Filter MeasureTheory
open JPCube (Cantor)
open scoped Topology

noncomputable def bankFlips {I : Type*} (F : Finset (I × ℕ)) (i : I) : Finset ℕ := by
  classical
  exact (F.filter fun q => q.1 = i).image Prod.snd

theorem mem_bankFlips {I : Type*} (F : Finset (I × ℕ)) (i : I) (d : ℕ) :
    d ∈ bankFlips F i ↔ (i,d) ∈ F := by
  classical
  constructor
  · intro h
    obtain ⟨⟨j,t⟩, hp, rfl⟩ := Finset.mem_image.mp h
    have hp' : (j,t) ∈ F ∧ j = i := Finset.mem_filter.mp hp
    exact hp'.2 ▸ hp'.1
  · intro h
    exact Finset.mem_image.mpr ⟨(i,d), Finset.mem_filter.mpr ⟨h,rfl⟩,rfl⟩

noncomputable def bankFlip {I : Type*} (F : Finset (I × ℕ)) : (I → Cantor) ≃ₜ (I → Cantor) where
  toEquiv := ⟨fun x i => JPCube.flip (bankFlips F i) (x i),
    fun x i => JPCube.flip (bankFlips F i) (x i),
    fun x => funext fun i => JPCube.flip_flip (bankFlips F i) (x i),
    fun x => funext fun i => JPCube.flip_flip (bankFlips F i) (x i)⟩
  continuous_toFun := continuous_pi fun i => (JPCube.continuous_flip _).comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i => (JPCube.continuous_flip _).comp (continuous_apply i)

theorem bankFlip_eZero {I : Type*} (F : Finset (I × ℕ)) (x : I → Cantor) (i : I) :
    CubeTrace.E0 (x i) (bankFlip F x i) :=
  AnchorLookup.e0_flip _ _

theorem exists_bankFlip_into {I : Type*} {O : Set (I → Cantor)} (hO : IsOpen O)
    (hne : O.Nonempty) (x : I → Cantor) : ∃ F, bankFlip F x ∈ O := by
  classical
  obtain ⟨y, hy⟩ := hne
  obtain ⟨I₀, V, hV, hSub⟩ := isOpen_pi_iff.mp hO y hy
  have hPref : ∀ i ∈ I₀, ∃ n, PiNat.cylinder (y i) n ⊆ V i := by
    intro i hi
    obtain ⟨n, _, hn⟩ := JPCube.exists_prefix (hV i hi).1 (hV i hi).2 0
    exact ⟨n, hn⟩
  choose! n hn using hPref
  let N : ℕ := I₀.sup n
  let F := (I₀.product (Finset.range N)).filter fun q => x q.1 q.2 ≠ y q.1 q.2
  refine ⟨F, hSub ?_⟩
  intro i hi
  apply hn i hi
  apply PiNat.mem_cylinder_iff.mpr
  intro d hd
  have hmem : ((i,d) : I × ℕ) ∈ I₀.product (Finset.range N) :=
    Finset.mem_product.mpr ⟨hi, Finset.mem_range.mpr (hd.trans_le (Finset.le_sup hi))⟩
  have hx : d ∈ bankFlips F i ↔ x i d ≠ y i d := by
    rw [mem_bankFlips, Finset.mem_filter]
    exact and_iff_right hmem
  change JPCube.flip (bankFlips F i) (x i) d = y i d
  unfold JPCube.flip
  by_cases he : x i d = y i d
  · rw [ite_eq_right (not_congr hx |>.mpr (not_not.mpr he))]
    exact he
  · rw [ite_eq_left (hx.mpr he)]
    cases h : x i d <;> cases h' : y i d <;> simp_all

theorem bank_zero_one {I : Type*} [Countable I] {D : Set (I → Cantor)}
    (hD : BaireMeasurableSet D)
    (hi : ∀ x y : I → Cantor, (∀ i, CubeTrace.E0 (x i) (y i)) → (x ∈ D ↔ y ∈ D)) :
    IsMeagre D ∨ D ∈ residual (I → Cantor) := by
  classical
  by_cases hm : IsMeagre D
  · exact Or.inl hm
  right
  obtain ⟨O, hO, hDO⟩ := hD.residualEq_isOpen
  have hDO' := eventuallyEqSet_iff.mp hDO
  have hne : O.Nonempty := by
    by_contra hn
    apply hm
    dsimp [IsMeagre]
    filter_upwards [hDO'] with y hy
    exact fun hd => hn ⟨y,hy.mp hd⟩
  have hbad : IsMeagre (O \ D) := by
    dsimp [IsMeagre]
    filter_upwards [hDO'] with y hy
    exact fun hb => hb.2 (hy.mpr hb.1)
  have hall (F : Finset (I × ℕ)) : ∀ᶠ x in residual (I → Cantor), bankFlip F x ∉ O \ D :=
    hbad.preimage_of_isOpenMap (bankFlip F).continuous (bankFlip F).isOpenMap
  filter_upwards [eventually_countable_forall.mpr hall] with x hx
  obtain ⟨F, hF⟩ := exists_bankFlip_into hO hne x
  apply (hi x (bankFlip F x) (bankFlip_eZero F x)).mpr
  by_contra h
  exact hx F ⟨hF,h⟩

def leftRead (k : ℕ) (z : SharedSlots k → Cantor) : Matrix :=
  fun j => z ⟨(j,false), by simp⟩

def tailSplice (k : ℕ) (x t : Matrix) : Matrix :=
  fun j => if j < k then x j else t (j-k)

def rightRead (k : ℕ) (z : SharedSlots k → Cantor) : Matrix :=
  fun j => if h : j < k then leftRead k z j else z ⟨(j,true), fun _ => Nat.le_of_not_gt h⟩

theorem continuous_leftRead (k : ℕ) : Continuous (leftRead k) :=
  continuous_pi fun _ => continuous_apply _

theorem continuous_rightRead (k : ℕ) : Continuous (rightRead k) := by
  apply continuous_pi
  intro j
  by_cases h : j < k
  · simpa only [rightRead, dite_eq_left h, leftRead] using
      (continuous_apply (⟨(j,false), by simp⟩ : SharedSlots k))
  · simpa only [rightRead, dite_eq_right h] using
      (continuous_apply (⟨(j,true), fun _ => Nat.le_of_not_gt h⟩ : SharedSlots k))

theorem leftRead_sharedRead (k : ℕ) (x y : Matrix) :
    leftRead k (sharedRead k x y) = x := by
  funext j
  simp [leftRead, sharedRead]

theorem rightRead_sharedRead (k : ℕ) (x y : Matrix) (hxy : ∀ j < k, x j = y j) :
    rightRead k (sharedRead k x y) = y := by
  funext j
  by_cases hj : j < k
  · simpa only [rightRead, dite_eq_left hj, leftRead_sharedRead] using hxy j hj
  · simp [rightRead, hj, sharedRead]

def doubleChart (k : ℕ) : (Matrix × Matrix) ≃ₜ (SharedSlots k → Cantor) where
  toEquiv :=
    { toFun := fun xt s => if s.val.2 = true then xt.2 (s.val.1-k) else xt.1 s.val.1
      invFun := fun z => (leftRead k z, fun j => z ⟨(j+k,true), fun _ => by omega⟩)
      left_inv := by
        intro p
        apply Prod.ext
        · funext j
          simp [leftRead]
        · funext j
          simp
      right_inv := by
        intro z
        funext s
        rcases s with ⟨⟨r,b⟩,h⟩
        cases b
        · rfl
        · have hr : k ≤ r := h rfl
          simp only [ite_true, Nat.sub_add_cancel hr] }
  continuous_toFun := by
    apply continuous_pi
    intro s
    rcases s with ⟨⟨r,b⟩,_⟩
    cases b
    · exact (continuous_apply r).comp continuous_fst
    · exact (continuous_apply (r-k)).comp continuous_snd
  continuous_invFun := (continuous_leftRead k).prodMk (continuous_pi fun _ => continuous_apply _)

theorem doubleChart_left (k : ℕ) (x t : Matrix) : leftRead k (doubleChart k (x,t)) = x := by
  rfl

theorem doubleChart_right (k : ℕ) (x t : Matrix) :
    rightRead k (doubleChart k (x,t)) = tailSplice k x t := by
  funext j
  by_cases hj : j < k
  · simp only [rightRead, tailSplice, dite_eq_left hj, ite_eq_left hj, doubleChart_left]
  · simp only [rightRead, tailSplice, dite_eq_right hj, ite_eq_right hj]
    rfl

def chartAgree (R : Matrix → Matrix → Prop) (k : ℕ) : Set (SharedSlots k → Cantor) :=
  {z | R (leftRead k z) (rightRead k z)}

theorem chartAgree_invariant (R : Matrix → Matrix → Prop) (hR : Equivalence R)
    (hExt : ∀ x y, CubeTrace.E3 x y → R x y) (k : ℕ) :
    ∀ z w : SharedSlots k → Cantor, (∀ i, CubeTrace.E0 (z i) (w i)) →
      (z ∈ chartAgree R k ↔ w ∈ chartAgree R k) := by
  intro z w h
  have hL : R (leftRead k z) (leftRead k w) := hExt _ _ fun j => h _
  have hP : R (rightRead k z) (rightRead k w) := by
    apply hExt
    intro j
    by_cases hj : j < k
    · simpa only [rightRead, dite_eq_left hj, leftRead] using h ⟨(j,false), by simp⟩
    · simpa only [rightRead, dite_eq_right hj] using h ⟨(j,true),fun _ => Nat.le_of_not_gt hj⟩
  exact ⟨fun hz => hR.trans (hR.symm hL) (hR.trans hz hP),
    fun hw => hR.trans hL (hR.trans hw (hR.symm hP))⟩

theorem finite_prefix_of_residual_chart (R : Matrix → Matrix → Prop) (hR : Equivalence R)
    (hExt : ∀ x y, CubeTrace.E3 x y → R x y) {k : ℕ}
    (h : chartAgree R k ∈ residual (SharedSlots k → Cantor)) :
    ∃ C : Set Matrix, C ∈ residual Matrix ∧
      ∀ x ∈ C, ∀ y ∈ C, (∀ j < k, CubeTrace.E0 (x j) (y j)) → R x y := by
  have hpre := (show IsMeagre ((chartAgree R k)ᶜ) by simpa only [IsMeagre, compl_compl] using h).preimage_of_isOpenMap
    (doubleChart k).continuous (doubleChart k).isOpenMap
  have hEq : (doubleChart k) ⁻¹' chartAgree R k =
      {xt : Matrix × Matrix | R xt.1 (tailSplice k xt.1 xt.2)} := by
    ext ⟨x,t⟩
    change R (leftRead k (doubleChart k (x,t))) (rightRead k (doubleChart k (x,t))) ↔
      R x (tailSplice k x t)
    rw [doubleChart_left, doubleChart_right]
  have hP : {xt : Matrix × Matrix | R xt.1 (tailSplice k xt.1 xt.2)} ∈ residual (Matrix × Matrix) := by
    simpa only [IsMeagre, preimage_compl, compl_compl, hEq] using hpre
  let C : Set Matrix := {x | {t | R x (tailSplice k x t)} ∈ residual Matrix}
  have hC : C ∈ residual Matrix := TauCeti.eventually_eventually_left_of_mem_residual hP
  refine ⟨C, hC, ?_⟩
  intro x hx y hy hp
  have hx' : ∀ᶠ t : Matrix in residual Matrix, R x (tailSplice k x t) := hx
  have hy' : ∀ᶠ t : Matrix in residual Matrix, R y (tailSplice k y t) := hy
  let : Nonempty Matrix := ⟨fun _ _ => false⟩
  obtain ⟨t, ht⟩ := (dense_of_mem_residual (hx'.and hy')).nonempty
  have hs : R (tailSplice k x t) (tailSplice k y t) := by
    apply hExt
    intro j
    by_cases hj : j < k
    · simpa only [tailSplice, ite_eq_left hj] using hp j hj
    · simp only [tailSplice, ite_eq_right hj]
      exact Set.finite_empty.subset (by simp)
  exact hR.trans ht.1 (hR.trans hs (hR.symm ht.2))

/-- Shani's finite-prefix dichotomy, with the same E₀ᵏ and E₀^ω as the book.
Analyticity is used only through the Baire property of the continuous pair tests. -/
theorem shani_baire_chart_dichotomy (R : Matrix → Matrix → Prop) (hR : Equivalence R)
    (hExt : ∀ x y, CubeTrace.E3 x y → R x y)
    (hBP : ∀ k, BaireMeasurableSet (chartAgree R k)) :
    (∃ f : Matrix → Matrix, Continuous f ∧
      ∀ x y, CubeTrace.E3 x y ↔ R (f x) (f y)) ∨
    (∃ k : ℕ, ∃ C : Set Matrix, C ∈ residual Matrix ∧
      ∀ x ∈ C, ∀ y ∈ C, (∀ j < k, CubeTrace.E0 (x j) (y j)) → R x y) := by
  classical
  by_cases hr : ∃ k, chartAgree R k ∈ residual (SharedSlots k → Cantor)
  · obtain ⟨k,hk⟩ := hr
    exact Or.inr ⟨k,finite_prefix_of_residual_chart R hR hExt hk⟩
  left
  have hM (k : ℕ) : IsMeagre (chartAgree R k) :=
    (bank_zero_one (hBP k) (chartAgree_invariant R hR hExt k)).resolve_right
      (fun h => hr ⟨k,h⟩)
  have hD (k : ℕ) : ∃ U : ℕ → Set (SharedSlots k → Cantor),
      (∀ i, IsOpen (U i)) ∧ (∀ i, Dense (U i)) ∧ (⋂ i, U i) ⊆ (chartAgree R k)ᶜ := by
    obtain ⟨A, hm, hg, hd⟩ := mem_residual.mp (hM k)
    obtain ⟨U, hu, rfl⟩ := hg.eq_iInter_nat
    exact ⟨U, hu, fun i => hd.mono (iInter_subset U i), hm⟩
  choose U hUo hUd hUR using hD
  let D : ChartTests := ⟨U,hUo,hUd⟩
  refine ⟨fused D, continuous_fused D, fun x y => ⟨fun h => hExt _ _ (fused_eThree_hom D h), ?_⟩⟩
  intro h
  by_contra hn
  have hk_ex : ∃ k, ¬ CubeTrace.E0 (x k) (y k) := by
    by_contra! hAll
    exact hn hAll
  let k := Nat.find hk_ex
  have hk := Nat.find_spec hk_ex
  let y' : Matrix := fun j => if j < k then x j else y j
  have hyy' : CubeTrace.E3 y' y := by
    intro j
    by_cases hj : j < k
    · have he := Classical.not_not.mp (Nat.find_min hk_ex hj)
      simpa only [y', ite_eq_left hj] using he
    · exact (CubeTrace.e0_iff_eventual _ _).mpr ⟨0, by simp only [y', ite_eq_right hj, implies_true]⟩
  have hh : ∀ j < k, fused D x j = fused D y' j := by
    intro j hj
    apply fused_row_congr
    intro r hr
    simp only [y', ite_eq_left (hr.trans_lt hj)]
  have hk' : ¬ CubeTrace.E0 (x k) (y' k) := by
    simpa only [y', ite_eq_right (Nat.lt_irrefl k)] using hk
  have hBad := hUR k (fused_chart_of_not_eZero D x y' hk')
  have hGood : R (fused D x) (fused D y') :=
    hR.trans h (hR.symm (hExt _ _ (fused_eThree_hom D hyy')))
  apply hBad
  change R (leftRead k (sharedRead k (fused D x) (fused D y')))
    (rightRead k (sharedRead k (fused D x) (fused D y')))
  rwa [leftRead_sharedRead, rightRead_sharedRead _ _ _ hh]

/-- Exact analytic coarsening statement of Shani's Theorem 3.2, with a continuous
reduction in the non-prefix branch. See arXiv:2408.01261, §§3.2–3.3. -/
theorem shani_analytic_dichotomy (R : Matrix → Matrix → Prop) (hR : Equivalence R)
    (hRA : AnalyticSet {p : Matrix × Matrix | R p.1 p.2})
    (hExt : ∀ x y, CubeTrace.E3 x y → R x y) :
    (∃ f : Matrix → Matrix, Continuous f ∧
      ∀ x y, CubeTrace.E3 x y ↔ R (f x) (f y)) ∨
    (∃ k : ℕ, ∃ C : Set Matrix, C ∈ residual Matrix ∧
      ∀ x ∈ C, ∀ y ∈ C, (∀ j < k, CubeTrace.E0 (x j) (y j)) → R x y) :=
by
  let : PolishSpace Matrix := (PolishSpace.mk : PolishSpace (ℕ → ℕ → Bool))
  apply shani_baire_chart_dichotomy R hR hExt
  intro k
  let : PolishSpace (SharedSlots k → Cantor) := PolishSpace.mk
  exact Chapter4.AnalyticBaire.analytic_continuous_test_baire hRA
    ((continuous_leftRead k).prodMk (continuous_rightRead k))

#print axioms shani_baire_chart_dichotomy
#print axioms shani_analytic_dichotomy
#print axioms bank_zero_one
#print axioms finite_prefix_of_residual_chart
end InvariantsUniversality.MarkedFreeze
