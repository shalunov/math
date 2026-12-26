import IU923BP
import IU923Swap
import IU923Borel
import IU923Graph

/-! Exchange one row outside finitely many bits at each step, staying
inside open approximations to the projection with a prescribed prefix. -/
open Set Filter Topology MeasureTheory
namespace IU923.Exchange

abbrev ArrayPair := W × W
abbrev Key := ℕ × ℕ × ℕ
abbrev ClosedData := Set (W × B × B)

local instance w_polish : PolishSpace W := PolishSpace.mk
local instance a_polish : PolishSpace ArrayPair := PolishSpace.mk
local instance z_polish : PolishSpace (ArrayPair × B × B) := PolishSpace.mk

variable {P : W → Set B} {R : ClosedData}

def Fail (P : W → Set B) (R : ClosedData) (k : Key) : Set ArrayPair :=
  {p | ∃ y w : B, (p.1,y,w) ∈ R ∧ y ∉ P p.2 ∧
    pre y k.1 = k.2.1 ∧ pre w k.1 = k.2.2}

theorem analytic_fail (hm : MeasurableSet {p : W × B | p.2 ∈ P p.1}) (hc : IsClosed R)
    (k : Key) : AnalyticSet (Fail P R k) := by
  let : BorelSpace ArrayPair := Prod.borelSpace
  let : BorelSpace (B × B) := Prod.borelSpace
  let : BorelSpace (ArrayPair × B × B) := Prod.borelSpace
  let S : Set (ArrayPair × B × B) := {p |
    (p.1.1,p.2) ∈ R ∧ p.2.1 ∉ P p.1.2 ∧
    pre p.2.1 k.1 = k.2.1 ∧ pre p.2.2 k.1 = k.2.2}
  have hs : MeasurableSet S := by
    have h₁ := hc.measurableSet.preimage
      (f := fun p : ArrayPair × B × B => (p.1.1,p.2)) (by fun_prop)
    have h₂ := hm.compl.preimage
      (f := fun p : ArrayPair × B × B => (p.1.2,p.2.1)) (by fun_prop)
    have h₃ : Continuous (fun p : ArrayPair × B × B => pre p.2.1 k.1) :=
      (continuous_pre _).comp (by fun_prop)
    have h₄ : Continuous (fun p : ArrayPair × B × B => pre p.2.2 k.1) :=
      (continuous_pre _).comp (by fun_prop)
    exact h₁.inter (h₂.inter ((isClosed_eq h₃ continuous_const).measurableSet.inter
      (isClosed_eq h₄ continuous_const).measurableSet))
  have he : Fail P R k = Prod.fst '' S := by
    ext p
    constructor
    · exact fun ⟨y,w,h⟩ => ⟨(p,y,w),h,rfl⟩
    · rintro ⟨⟨q,y,w⟩,h,he⟩
      change q = p at he
      subst p
      exact ⟨y,w,h⟩
  rw [he]
  exact hs.analyticSet.image_of_continuous continuous_fst

theorem stable_set (hm : MeasurableSet {p : W × B | p.2 ∈ P p.1}) (hc : IsClosed R) :
    ∃ H ∈ residual ArrayPair, ∀ p ∈ H, ∀ k, p ∈ Fail P R k → ∀ i,
      ∃ s, swapRow i s p ∈ H ∩ Fail P R k := by
  choose U hu h using fun k => analytic_open (analytic_fail hm hc k)
  obtain ⟨H,hH,he,hs⟩ := swapRow_residual (eventually_countable_forall.mpr h)
  refine ⟨H,hH,fun p hp k hk i => ?_⟩
  obtain ⟨s,hm⟩ := swapRow_near (hu k) ((he hp k).mp hk) i
  exact ⟨s, hs p hp i s, (he (hs p hp i s) k).mpr hm⟩

theorem agrees {x z : B} {n : ℕ} (h : pre z n = pre x n) :
    z ∈ PiNat.cylinder x n := by
  have e := List.ofFn_injective (Encodable.encode_injective h)
  exact PiNat.mem_cylinder_iff.mpr fun i hi => congrFun e ⟨i,hi⟩

structure Node where
  p : ArrayPair
  y : B
  w : B
  n : ℕ

def Good (P : W → Set B) (R : ClosedData) (H : Set ArrayPair) (L : Set B) (a : Node) : Prop :=
  a.p ∈ H ∧ P a.p.2 = L ∧ (a.p.1,a.y,a.w) ∈ R ∧ a.y ∉ L

def Step (i : ℕ) (K : Set B) (a b : Node) : Prop :=
  (∃ s, b.p = swapRow i s a.p) ∧ a.n < b.n ∧
    b.y ∈ PiNat.cylinder a.y b.n ∧ b.w ∈ PiNat.cylinder a.w b.n ∧
    PiNat.cylinder a.y b.n ⊆ Kᶜ

variable {H : Set ArrayPair} {L : Set B}

theorem next_node (hi : ∀ x z, F x z → P x = P z)
    (hH : ∀ p ∈ H, ∀ k, p ∈ Fail P R k → ∀ i, ∃ s, swapRow i s p ∈ H ∩ Fail P R k)
    (i : ℕ) {K : Set B} (hc : IsClosed K) (hK : K ⊆ L)
    (a : Node) (ha : Good P R H L a) :
    ∃ b, Good P R H L b ∧ Step i K a b := by
  obtain ⟨ha, hP, hr, hn⟩ := ha
  have hu : a.y ∈ Kᶜ := fun h => hn (hK h)
  obtain ⟨_,⟨y,m,rfl⟩,hy,hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open hu hc.isOpen_compl
  rw [← PiNat.mem_cylinder_iff_eq.mp hy] at hsub
  let n := max m (a.n + 1)
  let k : Key := (n,pre a.y n,pre a.w n)
  have hb : a.p ∈ Fail P R k := ⟨a.y,a.w,hr,by rwa [hP],rfl,rfl⟩
  obtain ⟨s,hs,z,w,hzw,hz,ez,ew⟩ := hH a.p ha k hb i
  have he := (hi _ _ (swapRow_F i s a.p)).trans hP
  rw [he] at hz
  exact ⟨⟨_,z,w,n⟩, ⟨hs,he,hzw,hz⟩, ⟨s,rfl⟩, Nat.lt_of_succ_le (le_max_right m (a.n+1)),
    agrees ez, agrees ew, (PiNat.cylinder_anti _ (le_max_left _ _)).trans hsub⟩

theorem chain (hi : ∀ x z, F x z → P x = P z)
    (hH : ∀ p ∈ H, ∀ k, p ∈ Fail P R k → ∀ i, ∃ s, swapRow i s p ∈ H ∩ Fail P R k)
    (a : Node) (ha : Good P R H L a) (K : ℕ → Set B)
    (hc : ∀ i, IsClosed (K i)) (hK : ∀ i, K i ⊆ L) :
    ∃ f : ℕ → Node, f 0 = a ∧ ∀ i, Good P R H L (f i) ∧ Step i (K i) (f i) (f (i+1)) := by
  let S := {b // Good P R H L b}
  have step (i : ℕ) (b : S) : ∃ c : S, Step i (K i) b.val c.val := by
    obtain ⟨c,hc,h⟩ := next_node hi hH i (hc i) (hK i) b.val b.property
    exact ⟨⟨c,hc⟩, h⟩
  choose g hg using step
  let f : ℕ → S := Nat.rec ⟨a,ha⟩ g
  exact ⟨fun i => (f i).val, rfl, fun i => ⟨(f i).property, hg i (f i)⟩⟩

theorem stationary {α : Type} (g : ℕ → α) (i : ℕ) (h : ∀ m ≥ i, g (m+1) = g m) :
    ∀ m ≥ i, g m = g i := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hmi ih => exact (h m hmi).trans ih

theorem prefix_limit (g : ℕ → B) (k : ℕ → ℕ) (hk : StrictMono k)
    (he : ∀ i, g (i+1) ∈ PiNat.cylinder (g i) (k (i+1))) :
    ∃ z, Tendsto g atTop (𝓝 z) ∧ ∀ i, z ∈ PiNat.cylinder (g i) (k (i+1)) := by
  let z : B := fun j => g j j
  have st (j i : ℕ) (h : j < k (i+1)) : ∀ m ≥ i, g m j = g i j :=
    stationary (fun m => g m j) i fun m hmi =>
      PiNat.mem_cylinder_iff.mp (he m) _ (h.trans_le (hk.monotone (Nat.succ_le_succ hmi)))
  have hj (j : ℕ) : j < k (j+1) := Nat.lt_of_succ_le (hk.id_le _)
  refine ⟨z, tendsto_pi_nhds.mpr (fun j => ?_), fun i => PiNat.mem_cylinder_iff.mpr ?_⟩
  · exact tendsto_const_nhds.congr' ((eventually_ge_atTop j).mono fun m hm => (st j j (hj j) m hm).symm)
  · intro j h
    exact (st j j (hj j) _ (le_max_left j i)).symm.trans (st j i h _ (le_max_right j i))

theorem array_limit (g : ℕ → ArrayPair) (hg : ∀ i, ∃ s, g (i+1) = swapRow i s (g i)) :
    ∃ x, Tendsto (fun i => (g i).1) atTop (𝓝 x) ∧ F x (g 0).2 := by
  choose s hs using hg
  let x : W := fun j => (g (j+1)).1 j
  have st (j : ℕ) : ∀ m ≥ j+1, (g m).1 j = x j := by
    refine stationary (fun n => (g n).1 j) (j+1) ?_
    intro n h
    rw [hs n]
    exact (swapRow_other _ _ _ _ (Nat.ne_of_lt h)).1
  refine ⟨x, tendsto_pi_nhds.mpr (fun j => ?_), ?_⟩
  · exact tendsto_const_nhds.congr' ((eventually_ge_atTop (j+1)).mono fun m hm => (st j m hm).symm)
  · have e (j : ℕ) : (g j).2 j = (g 0).2 j := by
      suffices ∀ n ≤ j, (g n).2 j = (g 0).2 j from this j le_rfl
      intro n
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih =>
        intro hn
        rw [hs n, (swapRow_other _ _ _ _ (Ne.symm (Nat.ne_of_lt hn))).2]
        exact ih (Nat.le_of_succ_le hn)
    refine Set.finite_empty.subset fun j hj => ?_
    have hd := swapRow_same j (s j) (g j)
    rw [← hs j, e] at hd
    exact (hj hd).elim

theorem typical_subset (hm : MeasurableSet {p : W × B | p.2 ∈ P p.1}) (hc : IsClosed R)
    (he : ∀ x y, y ∈ P x ↔ ∃ w, (x,y,w) ∈ R)
    (hi : ∀ x z, F x z → P x = P z) (hk : ∀ x, IsSigmaCompact (P x)) :
    ∀ᶠ p in residual ArrayPair, P p.1 ⊆ P p.2 := by
  obtain ⟨H,hH,h⟩ := stable_set hm hc
  filter_upwards [hH] with p hp
  intro z hz
  by_contra hn
  obtain ⟨v,hv⟩ := (he _ _).mp hz
  obtain ⟨K,hcK,hK⟩ := hk p.2
  let a : Node := ⟨p,z,v,0⟩
  obtain ⟨f,h0,hf⟩ := chain hi h a (L := P p.2) ⟨hp,rfl,hv,hn⟩ K
    (fun i => (hcK i).isClosed) (fun i => hK ▸ subset_iUnion K i)
  have sm : StrictMono (fun i => (f i).n) := strictMono_nat_of_lt_succ (fun i => (hf i).2.2.1)
  obtain ⟨x,hx,hfx⟩ := array_limit (fun i => (f i).p) (fun i => (hf i).2.1)
  obtain ⟨y,hy,hpy⟩ := prefix_limit (fun i => (f i).y) _ sm (fun i => (hf i).2.2.2.1)
  obtain ⟨w,hw,-⟩ := prefix_limit (fun i => (f i).w) _ sm (fun i => (hf i).2.2.2.2.1)
  have hmem : (x,y,w) ∈ R := hc.mem_of_tendsto (hx.prodMk_nhds (hy.prodMk_nhds hw))
    (Eventually.of_forall fun i => (hf i).1.2.2.1)
  have ht := (he x y).mpr ⟨w,hmem⟩
  rw [h0] at hfx
  rw [hi x p.2 hfx, ← hK] at ht
  obtain ⟨i,hi⟩ := mem_iUnion.mp ht
  exact (hf i).2.2.2.2.2 (hpy i) hi

theorem typical_equal (hl : light cp (fun p => p.2 ∈ P p.1))
    (hi : ∀ x z, F x z → P x = P z) (hk : ∀ x, IsSigmaCompact (P x)) :
    ∀ᶠ p in residual ArrayPair, P p.1 = P p.2 := by
  have hm := field_measurable hl
  obtain ⟨t,ht⟩ := hl.1
  let g (p : W × B × B) := ((p.1,p.2.1),p.2.2)
  have hc := (isClosed_witness continuous_cp t).preimage (f := g) (by unfold g; fun_prop)
  have hs := typical_subset hm hc (fun x y => ht (x,y)) hi hk
  have hs' := (tendsto_residual_of_isOpenMap continuous_swap
    (Homeomorph.prodComm W W).isOpenMap).eventually hs
  exact (hs.and hs').mono fun _ e => Set.Subset.antisymm e.1 e.2

end IU923.Exchange
