import IUFsigmaSectionApprox

namespace InvariantsUniversality.Chapter4.Eggleston
open Set Filter Topology MeasureTheory MeasurableSpace ProbabilityTheory Function
open JPCube (fairHaar)
open scoped Classical Topology ProbabilityTheory ENNReal
noncomputable section

structure ClosedNullRoom (F : Set (Cantor×Cantor)) (δ : ℝ≥0∞) (floor : ℕ) where
  center : Cantor
  len : ℕ
  lower : floor≤len
  bag : Set Cantor
  uncountable : ¬bag.Countable
  anchor : Cantor
  anchor_mem : anchor∈bag
  inCylinder : bag⊆PiNat.cylinder center len
  tight : ∀ x∈bag,∀ y∈bag,
    fairHaar (SDiff.sdiff (dyadicVerticalSection F x) (dyadicVerticalSection F y))≤δ

def ClosedNullRoom.region {F : Set (Cantor×Cantor)} {δ : ℝ≥0∞} {n : ℕ}
    (R : ClosedNullRoom F δ n) : Set Cantor :=
  PiNat.cylinder R.center R.len

theorem ClosedNullRoom.region_clopen {F : Set (Cantor×Cantor)} {δ : ℝ≥0∞} {n : ℕ}
    (R : ClosedNullRoom F δ n) : IsClopen R.region :=
  closedNull_cylinder_clopen ..

theorem ClosedNullRoom.anchor_region {F : Set (Cantor×Cantor)} {δ : ℝ≥0∞} {n : ℕ}
    (R : ClosedNullRoom F δ n) : R.anchor∈R.region :=
  R.inCylinder R.anchor_mem

theorem closedNull_room_root {F : Set (Cantor×Cantor)} (hF : IsClosed F)
    (A : Set Cantor) (hA : ¬A.Countable) {ε : ℝ≥0∞} (he : 0<ε) :
    ∃ R : ClosedNullRoom F ε 0, R.bag⊆A := by
  obtain ⟨B,hsub,hB,ht⟩ := closedNull_tight_uncountable_bank hF A hA ε he
  have hn : B.Nonempty := by
    by_contra h
    exact hB ((Set.not_nonempty_iff_eq_empty.1 h).symm ▸ countable_empty)
  refine ⟨⟨hn.choose,0,le_rfl,B,hB,hn.choose,hn.choose_spec,?_,ht⟩,hsub⟩
  exact fun x _=>PiNat.mem_cylinder_iff.2 fun i h=> (Nat.not_lt_zero i h).elim

theorem ClosedNullRoom.two_children {F : Set (Cantor×Cantor)} (hF : IsClosed F)
    {δ ε : ℝ≥0∞} (he : 0<ε) {n : ℕ} (R : ClosedNullRoom F δ n) :
    ∃ C : Bool→ClosedNullRoom F ε (n+1),
      (∀ b,(C b).bag⊆R.bag) ∧
      (∀ b,(C b).region⊆R.region) ∧
      Disjoint (C false).region (C true).region := by
  obtain ⟨x,y,L,hx,hy,hL,dis,hxl,hyl⟩ :=
    closedNull_uncountable_cylinder_split R.bag R.uncountable (max R.len (n+1))
  let z (b : Bool) := if b then y else x
  have zmem (b : Bool) : z b∈R.bag := by cases b <;> assumption
  have un (b : Bool) : ¬(R.bag∩PiNat.cylinder (z b) L).Countable := by cases b <;> assumption
  have obtainBag (b : Bool) := closedNull_tight_uncountable_bank hF _ (un b) ε he
  choose A hA ha ht using obtainBag
  have non (b : Bool) : (A b).Nonempty := by
    by_contra h
    exact (ha b) ((Set.not_nonempty_iff_eq_empty.1 h).symm ▸ countable_empty)
  let C (b : Bool) : ClosedNullRoom F ε (n+1) :=
    ⟨z b,L,(le_max_right _ _).trans hL,A b,ha b,(non b).choose,(non b).choose_spec,fun _ h=>(hA b h).2,ht b⟩
  exact ⟨C,fun b _ h=>(hA b h).1,fun b=>
    closedNull_cylinder_subset (R.inCylinder (zmem b)) ((le_max_left _ _).trans hL),dis⟩

def ClosedNullLevel : ℕ→Type
  | 0 => PUnit
  | n+1 => ClosedNullLevel n×Bool

instance closedNullLevelFintype : ∀ n,Fintype (ClosedNullLevel n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n+1 =>
    let _ : Fintype (ClosedNullLevel n) := closedNullLevelFintype n
    inferInstanceAs (Fintype (ClosedNullLevel n×Bool))

theorem closedNullLevel_card (n : ℕ) : Fintype.card (ClosedNullLevel n)=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (ClosedNullLevel n×Bool)=2^(n+1)
    rw [Fintype.card_prod,ih,Fintype.card_bool,pow_succ]

structure ClosedNullFusion (F : Set (Cantor×Cantor)) (budget : ℕ→ℝ≥0∞) where
  rooms : ∀ n,ClosedNullLevel n→ClosedNullRoom F (budget n) n
  bag_down : ∀ (n : ℕ) (k : ClosedNullLevel n) (b : Bool),
    (rooms (n+1) (k,b)).bag⊆(rooms n k).bag
  region_down : ∀ (n : ℕ) (k : ClosedNullLevel n) (b : Bool),
    (rooms (n+1) (k,b)).region⊆(rooms n k).region
  sibling_disjoint : ∀ (n : ℕ) (k : ClosedNullLevel n),
    Disjoint (rooms (n+1) (k,false)).region (rooms (n+1) (k,true)).region

theorem closedNull_build_fusion {F : Set (Cantor×Cantor)} (hF : IsClosed F)
    (budget : ℕ→ℝ≥0∞) (pos : ∀ n,0<budget n)
    (R : ClosedNullRoom F (budget 0) 0) :
    ∃ B : ClosedNullFusion F budget, B.rooms 0 PUnit.unit=R := by
  let spec (n : ℕ) (P : ClosedNullRoom F (budget n) n) := P.two_children hF (pos (n+1))
  let next (n : ℕ) (P : ClosedNullRoom F (budget n) n) := (spec n P).choose
  let cur : ∀ n,ClosedNullLevel n→ClosedNullRoom F (budget n) n :=
    Nat.rec (fun _=>R) (fun n prev k=>next n (prev k.1) k.2)
  exact ⟨⟨cur,fun n k b=>((spec n (cur n k)).choose_spec.1 b),
    fun n k b=>((spec n (cur n k)).choose_spec.2.1 b),
    fun n k=>((spec n (cur n k)).choose_spec.2.2)⟩,rfl⟩

namespace ClosedNullFusion
variable {F : Set (Cantor×Cantor)} {budget : ℕ→ℝ≥0∞} (B : ClosedNullFusion F budget)

def levelRegion (n : ℕ) : Set Cantor := ⋃ k : ClosedNullLevel n,(B.rooms n k).region

theorem levelRegion_closed (n : ℕ) : IsClosed (B.levelRegion n) :=
  isClosed_iUnion_of_finite fun k=>(B.rooms n k).region_clopen.1

theorem levelRegion_anti : Antitone B.levelRegion := by
  apply antitone_nat_of_succ_le
  intro n x hx
  obtain ⟨⟨k,b⟩,h⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨k,B.region_down n k b h⟩

def limit : Set Cantor := ⋂ n,B.levelRegion n

theorem limit_closed : IsClosed B.limit := isClosed_iInter B.levelRegion_closed

theorem descendant_region (n m : ℕ) (k : ClosedNullLevel n) (hn : n≤m) :
    ∃ l : ClosedNullLevel m,(B.rooms m l).region⊆(B.rooms n k).region := by
  induction m, hn using Nat.le_induction with
  | base => exact ⟨k,Subset.rfl⟩
  | succ m hm ih =>
    obtain ⟨l,hl⟩ := ih
    exact ⟨(l,false),(B.region_down m l false).trans hl⟩

theorem node_has_limit_point (n : ℕ) (k : ClosedNullLevel n) :
    ((B.rooms n k).region∩B.limit).Nonempty := by
  let U (m : ℕ) := (B.rooms n k).region∩B.levelRegion m
  have cl (m : ℕ) : IsClosed (U m) := (B.rooms n k).region_clopen.1.inter (B.levelRegion_closed m)
  have anti : Antitone U := fun _ _ le _ h=>⟨h.1,B.levelRegion_anti le h.2⟩
  have non (m : ℕ) : (U m).Nonempty := by
    rcases le_total n m with le|le
    · obtain ⟨l,hl⟩ := B.descendant_region n m k le
      exact ⟨_,hl (B.rooms m l).anchor_region,mem_iUnion.2 ⟨l,(B.rooms m l).anchor_region⟩⟩
    · exact ⟨_,(B.rooms n k).anchor_region,B.levelRegion_anti le
        (mem_iUnion.2 ⟨k,(B.rooms n k).anchor_region⟩)⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    U (fun m=>anti (Nat.le_succ m)) non (cl 0).isCompact cl
  exact ⟨x,(mem_iInter.1 hx 0).1,mem_iInter.2 fun m=>(mem_iInter.1 hx m).2⟩

theorem limit_nonempty : B.limit.Nonempty := (B.node_has_limit_point 0 PUnit.unit).mono inter_subset_right

theorem region_in_neighborhood
    {x : Cantor} {n : ℕ} (k : ClosedNullLevel n) (hx : x∈(B.rooms n k).region) :
    (B.rooms n k).region⊆PiNat.cylinder x n := by
  have e := closedNull_cylinder_eq hx
  change PiNat.cylinder (B.rooms n k).center (B.rooms n k).len⊆PiNat.cylinder x n
  rw [←e]
  exact closedNull_cylinder_subset (closedNull_cylinder_self x n) (B.rooms n k).lower

theorem limit_perfect : Perfect B.limit := by
  refine ⟨B.limit_closed,preperfect_iff_nhds.2 fun x hx W hW=>?_⟩
  obtain ⟨V,hVW,hV,hxV⟩ := mem_nhds_iff.1 hW
  obtain ⟨n,h⟩ := cantorCylinder_subset_open hV hxV
  obtain ⟨k,hk⟩ := mem_iUnion.1 (mem_iInter.1 hx n)
  have incl := ((B.region_in_neighborhood k hk).trans h).trans hVW
  by_cases hl : x∈(B.rooms (n+1) (k,false)).region
  · obtain ⟨y,hy,hyK⟩ := B.node_has_limit_point (n+1) (k,true)
    refine ⟨y,⟨incl (B.region_down n k true hy),hyK⟩,fun e=>?_⟩
    exact Set.disjoint_left.1 (B.sibling_disjoint n k) hl (e ▸ hy)
  · obtain ⟨y,hy,hyK⟩ := B.node_has_limit_point (n+1) (k,false)
    exact ⟨y,⟨incl (B.region_down n k false hy),hyK⟩,fun e=>hl (e ▸ hy)⟩

def core : Set Cantor := ⋂ (n : ℕ) (k : ClosedNullLevel n),dyadicVerticalSection F (B.rooms n k).anchor

theorem core_closed (hF : IsClosed F) : IsClosed B.core :=
  isClosed_iInter fun _=>isClosed_iInter fun _=>closedNull_vertical_closed hF _

theorem limit_core_rect (hF : IsClosed F) : B.limit×ˢB.core⊆F := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  have point (n : ℕ) : ∃ k,x∈(B.rooms n k).region := mem_iUnion.1 (mem_iInter.1 hx n)
  choose k hk using point
  let a (n : ℕ) := (B.rooms n (k n)).anchor
  have lim : Tendsto a atTop (𝓝 x) := by
    apply tendsto_nhds.2
    intro U hU xU
    obtain ⟨n,hn⟩ := cantorCylinder_subset_open hU xU
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hn (closedNull_cylinder_subset (closedNull_cylinder_self x n) hm
      (B.region_in_neighborhood (k m) (hk m) ((B.rooms m (k m)).anchor_region)))
  apply hF.mem_of_tendsto (lim.prodMk_nhds tendsto_const_nhds)
  exact Eventually.of_forall fun n=>mem_iInter.1 (mem_iInter.1 hy n) (k n)

end ClosedNullFusion

#print axioms closedNull_build_fusion
#print axioms ClosedNullFusion.limit_perfect
#print axioms ClosedNullFusion.limit_core_rect
end
end InvariantsUniversality.Chapter4.Eggleston
