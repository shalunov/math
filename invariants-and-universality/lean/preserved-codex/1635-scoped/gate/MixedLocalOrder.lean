import IU1635Iteration

/-! The transfer of the internal chain condition to the combined order
specializes the general antichain argument from Protect.lean to the
owner's actual gate predicates and activation events. The outer chain
bound on the preparation comes directly from Preparation. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u

namespace IU1635.Gates
open Set Cardinal Order Ordinal EastonGround LockedRows SparseNames ShelahActual
variable {θ ν : Cardinal.{u}}
local notation "V" => DeltaCount.Stage (succ ν)
local notation "W" => DeltaCount.Stage (succ (succ ν))
local notation "Q₀" => Prep θ ν
local notation "B" => PosetRO Q₀
local notation "R" => Data θ ν

variable (P : Gates θ ν)

theorem mixed_down {a b : Q₀} {d : R} (h : a ≤ b) (hl : P.Legal b d) :
    P.Legal a d := by
  intro i x hx
  have hh : (a,cut i d) ≤ (b,cut i d) := ⟨h,le_rfl⟩
  exact ⟨(P.one i x).lower hh (hl i x hx).1,
    fun y hy => (P.two i x y).lower hh ((hl i x hx).2 y hy)⟩

def mixed_gate (D : P.Full → Prop) (g : R) : B :=
  ⨆ w : {p : P.Full // p.val.2 = g ∧ D p}, condition w.val.val.1

theorem mixed_gate_live (D : P.Full → Prop) (g : R) : P.mixed_gate D g ≤ P.live g := by
  apply iSup_le
  intro w
  have hw : P.Legal w.val.val.1 g := Eq.mp (congrArg (P.Legal w.val.val.1) w.property.1) w.val.property.2
  exact le_iSup_of_le (⟨w.val.val.1,hw⟩ : {a : Q₀ // P.Legal a g}) le_rfl

theorem mixed_gate_intro (D : P.Full → Prop) (p : P.Full) (h : D p) :
    condition p.val.1 ≤ P.mixed_gate D p.val.2 :=
  le_iSup_of_le (⟨p,rfl,h⟩ : {s : P.Full // s.val.2 = p.val.2 ∧ D s}) le_rfl

theorem mixed_gate_elim {D : P.Full → Prop} {g : R} {a : Q₀} (ha : condition a ≤ P.mixed_gate D g) :
    ∃ b ≤ a, ∃ p : P.Full, b ≤ p.val.1 ∧ p.val.2 = g ∧ D p := by
  obtain ⟨r,hr,w,hw⟩ := condition_choose ha
  obtain ⟨b,hb,he⟩ := (lower_mem_double (principalDown Q₀ w.val.val.1) r).1
    ((condition_le_iff _ _).1 hw) r le_rfl
  exact ⟨b,hb.trans hr,w.val,he,w.property⟩


theorem mixed_live_elim {g : R} {a : Q₀} (ha : condition a ≤ P.live g) :
    ∃ b ≤ a, P.Legal b g := by
  obtain ⟨r,hr,w,hw⟩ := condition_choose ha
  obtain ⟨b,hb,he⟩ := (lower_mem_double (principalDown Q₀ w.val) r).1
    ((condition_le_iff _ _).1 hw) r le_rfl
  exact ⟨b,hb.trans hr,P.mixed_down he w.property⟩

def mixed_eventGate (X : PosetRO P.Full) := P.mixed_gate (fun w => condition w ≤ X)

def mixed_possible (X : PosetRO P.Full) : B := ⨆ g, P.mixed_eventGate X g

theorem mixed_possible_pos {X : PosetRO P.Full} (p : P.Full) (hp : condition p ≤ X) :
    condition p.val.1 ≤ P.mixed_possible X :=
  (P.mixed_gate_intro (fun w => condition w ≤ X) p hp).trans (le_iSup (P.mixed_eventGate X) p.val.2)

/-- Disjoint values cannot be forced with a common active refinement.
The two witnesses of the projected gates may require different earlier
conditions. Successive refinements produce an actual common condition. -/
theorem mixed_eventGate_disjoint {X Y : PosetRO P.Full} (hd : Disjoint X Y)
    {g h w : R} (hwg : w ≤ g) (hwh : w ≤ h) :
    (P.mixed_eventGate X g ⊓ P.mixed_eventGate Y h) ⊓ P.live w ≤ ⊥ := by
  intro p hp
  have he := (condition_le_iff _ _).2 hp
  obtain ⟨a,ha,x,hax,hg,hx⟩ :=
    P.mixed_gate_elim (D := fun r => condition r ≤ X) (he.trans (inf_le_left.trans inf_le_left))
  obtain ⟨b,hb,y,hby,hh,hy⟩ :=
    P.mixed_gate_elim (D := fun r => condition r ≤ Y)
      ((condition_mono ha).trans (he.trans (inf_le_left.trans inf_le_right)))
  obtain ⟨c,hc,hw⟩ := P.mixed_live_elim ((condition_mono (hb.trans ha)).trans (he.trans inf_le_right))
  let r : P.Full := ⟨(c,w),fun _ _ => trivial,hw⟩
  have hrx : r ≤ x := ⟨hc.trans (hb.trans hax),hg.symm ▸ hwg⟩
  have hry : r ≤ y := ⟨hc.trans hby,hh.symm ▸ hwh⟩
  exact (roSet_bot r ((condition_le_iff _ _).1
    ((le_inf ((condition_mono hrx).trans hx) ((condition_mono hry).trans hy)).trans
      (disjoint_iff_inf_le.1 hd)))).elim

/-- A disjoint family of arbitrary full-order events is locally bounded
in the preparation. The same proof works at both protected heights. -/
theorem mixed_bounds {L : Type u} [LinearOrder L] [WellFoundedLT L] {ρ : Cardinal.{u}}
    (hP : Protects Q₀ L ρ) (hSize : ∀ i : L, #(Iio i) ≤ ρ)
    (hCC : ActivatedNamedComparable L R P.live)
    (F : L → PosetRO P.Full) (hDis : ∀ x y, x ≠ y → Disjoint (F x) (F y))
    (p₀ : Q₀) (base : L) :
    ∃ p ≤ p₀, ∃ b : L, ∀ z > b, condition p ≤ (P.mixed_possible (F z))ᶜ := by
  classical
  let T' (x : L) := P.mixed_possible (F x)
  by_contra! hn
  have hUnb (b : L) : condition p₀ ≤ ⨆ x : Ioi b, T' x.val := by
    rw [condition_le_iff,roSet_iSup]
    intro r hr
    let U : B := ⨆ x : Ioi b, T' x.val
    have hNo : ¬ condition r ≤ Uᶜ := by
      intro h
      obtain ⟨z,hz,hnz⟩ := hn r hr b
      exact hnz (h.trans (compl_le_compl (le_iSup_of_le (⟨z,hz⟩ : Ioi b) le_rfl)))
    rw [condition_le_iff] at hNo
    change r ∉ ((U : LowerSet Q₀)ᶜ) at hNo
    have hNeg := (lower_mem_hnot (U : LowerSet Q₀) r).not.mp hNo
    push Not at hNeg
    obtain ⟨s,hs,hsT⟩ := hNeg
    have hRead : condition s ≤ U := (condition_le_iff s U).2 hsT
    obtain ⟨t,ht,x,hx⟩ := condition_choose (D := fun x : Ioi b => T' x.val) hRead
    exact ⟨t,ht.trans hs,x,(condition_le_iff _ _).1 hx⟩
  let D (i x : L) := namedIncreasingRead T' i x
  let A (i : L) (g : R) := ⨆ x, D i x ⊓ P.mixed_eventGate (F x) g
  have hTot (i : L) : condition p₀ ≤ ⨆ g, A i g ⊓ P.live g := by
    apply (namedIncreasingRead_total hP hSize T' p₀ base hUnb i).trans
    apply iSup_le
    intro x
    have h := namedIncreasingRead_le T' i x
    change D i x ≤ ⨆ g : R, P.mixed_eventGate (F x) g at h
    change D i x ≤ ⨆ g, A i g ⊓ P.live g
    rw [← inf_eq_left.2 h,inf_iSup_eq]
    apply iSup_le
    intro g
    exact le_iSup_of_le g (le_inf (le_iSup (fun x => D i x ⊓ P.mixed_eventGate (F x) g) x)
      (inf_le_right.trans (P.mixed_gate_live (fun r => condition r ≤ F x) g)))
  obtain ⟨r,_,i,j,hij,g,h,w,hwg,hwh,hRead⟩ := hCC A p₀ hTot
  obtain ⟨s,hs,x,hx⟩ := condition_choose (show condition r ≤ A i g from
    hRead.trans (inf_le_left.trans inf_le_left))
  obtain ⟨t,ht,y,hy⟩ := condition_choose (show condition s ≤ A j h from
    (condition_mono hs).trans (hRead.trans (inf_le_left.trans inf_le_right)))
  have h1 := (condition_mono ht).trans hx
  have hlt : x < y := by
    apply lt_of_not_ge
    intro hn'
    have hd := namedIncreasingRead_increasing T' hij hn'
    exact roSet_bot t ((condition_le_iff _ _).1 ((le_inf (h1.trans inf_le_left)
      (hy.trans inf_le_left)).trans (disjoint_iff_inf_le.1 hd)))
  exact roSet_bot t ((condition_le_iff _ _).1
    ((le_inf (le_inf (h1.trans inf_le_right) (hy.trans inf_le_right))
        ((condition_mono (ht.trans hs)).trans (hRead.trans inf_le_right))).trans
      (P.mixed_eventGate_disjoint (hDis x y hlt.ne) hwg hwh)))

/-- No cofinal sequence of length at most ν in the checked ν⁺, even
when the name uses both the preparation and all signed coordinates. -/
theorem mixed_protects (hν : ν.IsRegular)
    (hGCH : ∀ b, ℵ₀ ≤ b → b < ν → (2 : Cardinal) ^ b = succ b)
    (base : V) (hCC : CC P) : Protects P.Full V ν := by
  have hP : Protects Q₀ V ν := coherent_preparation_middle_protection_gch hν hGCH
  have hSize (i : V) : #(Iio i) ≤ ν := lt_succ_iff.1 (DeltaCount.stage_initial_small i)
  intro I hI F _ hDis
  let E (i : I) (b : V) : B := (⨆ x : Ioi b, P.mixed_possible (F i x.val))ᶜ
  have hE (i : I) : (⨆ b, E i b) = ⊤ := by
    apply eq_top_of_all_roSet
    intro p
    apply (roSet_iSup _ _).2
    intro r hr
    obtain ⟨s,hs,b,hb⟩ := P.mixed_bounds hP hSize hCC (F i) (hDis i) r base
    refine ⟨s,hs,b,(condition_le_iff _ _).1 ?_⟩
    unfold E
    rw [compl_iSup]
    exact le_iInf fun x => hb x.val x.property
  have hMono (i : I) : Monotone (E i) := by
    intro b c hbc
    apply compl_le_compl
    apply iSup_le
    intro x
    exact le_iSup_of_le (⟨x.val,hbc.trans_lt x.property⟩ : Ioi b) le_rfl
  apply bot_unique
  intro w hw
  obtain ⟨a,ha,b,hb⟩ := joint_witness_bound hP hI E w.val.1 hE
  have hBound (i : I) : condition a ≤ E i b :=
    (hb i).trans (iSup_le fun z => hMono i z.property)
  let w' : P.Full := ⟨(a,w.val.2),fun _ _ => trivial,P.mixed_down ha w.property.2⟩
  have hw' : w' ≤ w := ⟨ha,le_rfl⟩
  have hw'' := ((CofEvent F : PosetRO P.Full) : LowerSet P.Full).lower hw' hw
  have hPos : condition w' ≤ ⨆ i : I, ⨆ x : Ioi b, F i x.val :=
    (condition_le_iff _ _).2 ((roSet_iInf _ _).1 hw'' b)
  obtain ⟨s,hs,i,hi⟩ := condition_choose hPos
  obtain ⟨t,ht,x,hx⟩ := condition_choose hi
  have hta : t.val.1 ≤ a := (ht.trans hs).1
  have hn : condition t.val.1 ≤ (P.mixed_possible (F i x.val))ᶜ :=
    ((condition_mono hta).trans (hBound i)).trans
      (compl_le_compl (le_iSup (fun x : Ioi b => P.mixed_possible (F i x.val)) x))
  exact (incompatible_decided_signs t.val.1 _ (P.mixed_possible_pos t hx) hn).elim

/-- Reindex the inner chain condition by a larger cardinal. An arbitrary
injection suffices because the activation test is symmetric. -/
theorem mixed_larger_comparable (hCC : CC P) : ActivatedNamedComparable W R P.live := by
  have hVW : #V ≤ #W := (mk_ord_toType _).trans_le
    ((lt_succ _).le.trans_eq (mk_ord_toType _).symm)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 hVW
  intro A p hA
  obtain ⟨q,hq,i,j,hij,g,h,w,hwg,hwh,hB⟩ := hCC (fun i => A (e i)) p (fun i => hA (e i))
  rcases lt_or_gt_of_ne (e.injective.ne hij.ne) with hl|hl
  · exact ⟨q,hq,e i,e j,hl,g,h,w,hwg,hwh,hB⟩
  · refine ⟨q,hq,e j,e i,hl,h,g,w,hwh,hwg,?_⟩
    rw [inf_comm (A (e j) h) (A (e i) g)]
    exact hB

/-- The whole order has the ν⁺⁺ chain condition. A maximal preparation
antichain of local mixed_bounds has size < ν⁺⁺ and hence a single ordinal bound.
A putative higher member of the antichain contradicts predensity. -/
theorem mixed_outer_cc (hν : ν.IsRegular) (hQ : DeltaCount.ChainCondition (succ (succ ν)) (@Compatible Q₀ _))
    (hCC : CC P) :
    DeltaCount.ChainCondition (succ (succ ν)) (@Compatible P.Full _) := by
  classical
  have hr : (succ (succ ν)).IsRegular := isRegular_succ (hν.aleph0_le.trans (lt_succ _).le)
  have hp : Protects Q₀ W (succ ν) := Protects.of_cc hr (lt_succ _) hQ
  have hcof : Order.cof W = succ (succ ν) := DeltaCount.stage_cof hr
  have : Nonempty W := mk_ne_zero_iff.1 ((mk_ord_toType _).trans_ne
    (aleph0_pos.trans_le hr.aleph0_le).ne')
  have : NoMaxOrder W := (noTopOrder_iff_noMaxOrder W).1 (Order.one_lt_cof_iff.1
    ((one_lt_aleph0.trans_le hr.aleph0_le).trans_eq hcof.symm))
  have hSize (i : W) : #(Iio i) ≤ succ ν := lt_succ_iff.1 (DeltaCount.stage_initial_small i)
  apply DeltaCount.cc_of_stage
  intro f
  by_contra! hn
  let F (z : W) := condition (f z)
  have hd (x y : W) (hne : x ≠ y) : Disjoint (F x) (F y) :=
    condition_disjoint_of_incompatible (hn x y hne)
  let D (a : Q₀) := ∃ b : W, ∀ z > b, condition a ≤ (P.mixed_possible (F z))ᶜ
  have dense : DenseBelow D := fun p =>
    P.mixed_bounds hp hSize (P.mixed_larger_comparable hCC) F hd p (Classical.arbitrary W)
  obtain ⟨A,hA,hPair,hCov⟩ := exists_deciding_antichain D dense
  have hSmall : #A < succ (succ ν) := hQ A (fun _ ha _ hb hne => hPair ha hb hne)
  choose bound hbound using (show ∀ a : A, D a.val from fun a => hA _ a.property)
  obtain ⟨b,hb⟩ : BddAbove (range bound) :=
    BddAbove.of_not_isCofinal (fun hc =>
      ((mk_range_le.trans_lt hSmall).trans_eq hcof.symm).not_ge (Order.cof_le hc))
  obtain ⟨z,hz⟩ := exists_gt b
  obtain ⟨a,ha,r,hrz,hra⟩ := hCov (f z).val.1
  have hpos : condition r ≤ P.mixed_possible (F z) :=
    (condition_mono hrz).trans (P.mixed_possible_pos (f z) le_rfl)
  have hneg := (condition_mono hra).trans (hbound ⟨a,ha⟩ z
    ((hb (mem_range_self (⟨a,ha⟩ : A))).trans_lt hz))
  exact incompatible_decided_signs r _ hpos hneg

#print axioms mixed_protects
#print axioms mixed_outer_cc
end IU1635.Gates

namespace IU1635.Gates
open Set Cardinal Order Ordinal EastonGround LockedRows SparseNames ShelahActual SparseSpectrum
variable {θ ν : Cardinal.{u}} (g : Gates θ ν)
local notation "V" => DeltaCount.Stage (succ ν)
local notation "Q₀" => Prep θ ν

/-- A union of short descending chains retains all pair gates, even when
the two atoms entered at different stages of the chain. -/
theorem ground_closed (hν : ν.IsRegular) (hp : ClosedBelow ν (Prep θ ν))
    (S : Set (DeltaCount.Stage θ)) : ClosedBelow ν (g.OrderAt S) := by
  intro o ho f hf
  have hI := (mk_toType o).trans_lt ho
  obtain ⟨p,hp⟩ := hp o ho (fun i => (f i).val.1) (fun _ _ h => (hf h).1)
  let F := fun i => (f i).val.2.graph
  let d : Data θ ν := ⟨graphUnion hν hI F,⋃ i, (f i).val.2.entries,
    (card_iUnion_lt_iff_forall_of_isRegular hν hI).2 (fun i => (f i).val.2.small)⟩
  have hD (i : o.ToType) : d ≤ (f i).val.2 :=
    ⟨graphUnion_stronger hν hI F (fun j k => ⟨max j k,(hf (le_max_left _ _)).2.1,
      (hf (le_max_right _ _)).2.1⟩) i, fun _ h => mem_iUnion.2 ⟨i,h⟩⟩
  have hc (i : o.ToType) (t : DeltaCount.Stage θ) :
      (p,cut t d) ≤ ((f i).val.1,cut t (f i).val.2) :=
    ⟨hp i,(hD i).1,fun _ m => ⟨(hD i).2 m.1,m.2⟩⟩
  have hs : ∀ z ∈ d.entries, z.1 ∈ S := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.1 hz
    exact (f i).property.1 z hi
  refine ⟨⟨(p,d),hs,?_⟩,fun i => ⟨hp i,hD i⟩⟩
  intro t a ha
  obtain ⟨i,hi⟩ := mem_iUnion.1 ha
  refine ⟨(g.one t a).lower (hc i t) ((f i).property.2 t a hi).1,?_⟩
  intro b hb
  obtain ⟨j,hj⟩ := mem_iUnion.1 hb
  exact (g.two t a b).lower (hc (max i j) t) (((f (max i j)).property.2 t a
    ((hf (le_max_left i j)).2.2 hi)).2 b ((hf (le_max_right i j)).2.2 hj))

theorem full_size (hθ : ℵ₀ ≤ θ) (hν : ν.IsRegular) (hp : #(Prep θ ν) = θ)
    (hs : g.Size) : #g.Full = θ := by
  let f : FirstGraph V ν :=
    ⟨∅,(Cardinal.mk_eq_zero_iff.2 ⟨fun x => x.property⟩).trans_lt hν.pos,fun _ _ => False,fun h => h.elim,
      fun h => h.elim,fun h => h.elim⟩
  let d : Data θ ν := ⟨f,∅,(Cardinal.mk_eq_zero_iff.2 ⟨fun x => x.property⟩).trans_lt hν.pos⟩
  let j : Q₀ → g.Full := fun p => ⟨(p,d),fun _ _ => trivial,fun _ _ h => h.elim⟩
  have hj : Function.Injective j := fun _ _ h => congrArg (fun x : g.Full => x.val.1) h
  have hu : #g.Full ≤ #(Prep θ ν × Data θ ν) := mk_le_of_injective Subtype.val_injective
  rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id,hp] at hu
  exact (hu.trans ((mul_le_mul_right hs.1 θ).trans_eq (mul_eq_self hθ))).antisymm
    (hp.symm.trans_le (mk_le_of_injective hj))

#print axioms ground_closed
#print axioms full_size
end IU1635.Gates
