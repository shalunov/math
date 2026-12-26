import IU1636FullClosed

/-! Preservation of the regular upper bound needed for the successor
color step. Adapted from the single signed stage argument in
ActualSecondSignedDTwo, lines 17863–17963 (Apache 2.0). Here a gate is
defined by actual extensions in the entire order of IU1635.Gates. -/
noncomputable section
namespace IU.Model1636
open Cardinal Order Set EastonGround LockedRows
open DeltaCount (Stage)

variable {θ ν : Cardinal.{0}} {g : IU1635.Gates θ ν}
local notation "V" => Stage (succ ν)
local notation "Pr" => IU1635.Prep θ ν
local notation "B" => PosetRO (IU1635.Prep θ ν)
local notation "U" => IU1635.Data θ ν

def fullGate (X : PosetRO g.Full) (d : U) : B :=
  ⨆ t : {t : g.Full // t.val.2 = d ∧ condition t ≤ X}, condition t.val.val.1

def possible (X : PosetRO g.Full) : B := ⨆ d, fullGate X d

theorem possible_pos (t : g.Full) {X : PosetRO g.Full} (h : condition t ≤ X) :
    condition t.val.1 ≤ possible X :=
  le_iSup_of_le t.val.2 (le_iSup_of_le
    (⟨t,rfl,h⟩ : {z : g.Full // z.val.2 = t.val.2 ∧ condition z ≤ X}) le_rfl)

theorem gate_live (X : PosetRO g.Full) (d : U) : fullGate X d ≤ g.live d := by
  refine iSup_le fun t => le_iSup_of_le
    (⟨t.val.val.1, ?_⟩ : {p : Pr // g.Legal p d}) le_rfl
  exact (congrArg (g.Legal t.val.val.1) t.property.1).mp t.val.property.2

theorem gate_actual {p : Pr} {X : PosetRO g.Full} {d : U}
    (h : condition p ≤ fullGate X d) :
    ∃ t : g.Full, t.val.1 ≤ p ∧ t.val.2 = d ∧ condition t ≤ X := by
  obtain ⟨q,hq,t,ht⟩ := condition_choose h
  have ha : q ∈ roSet (condition t.val.val.1) := (condition_le_iff _ _).mp ht
  obtain ⟨s,hs,hsq⟩ := (lower_mem_double _ _).mp ha q le_rfl
  let r : g.Full := ⟨(s,t.val.val.2),fun _ _ => mem_univ _,live_move t.val.property.2 hsq⟩
  exact ⟨r,hs.trans hq,t.property.1,(condition_mono (show r ≤ t.val from
    ⟨hsq,le_rfl⟩)).trans t.property.2⟩

theorem disjoint_gates {X Y : PosetRO g.Full} (hd : Disjoint X Y)
    {a b w : U} (hwa : w ≤ a) (hwb : w ≤ b) :
    (fullGate X a ⊓ fullGate Y b) ⊓ g.live w ≤ ⊥ := by
  intro p hp
  have h := (condition_le_iff _ _).mpr hp
  obtain ⟨t,ht,ha,hX⟩ := gate_actual (h.trans (inf_le_left.trans inf_le_left))
  obtain ⟨s,hs,hb,hY⟩ := gate_actual ((condition_mono ht).trans
    (h.trans (inf_le_left.trans inf_le_right)))
  obtain ⟨r,hr,hw⟩ := realize_live ((condition_mono (hs.trans ht)).trans (h.trans inf_le_right))
  let z : g.Full := ⟨(r,w),fun _ _ => mem_univ _,hw⟩
  have hzt : z ≤ t := ⟨hr.trans hs,show w ≤ t.val.2 by rw [ha]; exact hwa⟩
  have hzs : z ≤ s := ⟨hr,show w ≤ s.val.2 by rw [hb]; exact hwb⟩
  exact (roSet_bot z ((condition_le_iff _ _).mp
    ((le_inf ((condition_mono hzt).trans hX) ((condition_mono hzs).trans hY)).trans
      (disjoint_iff_inf_le.mp hd)))).elim

set_option maxHeartbeats 1250000 in
theorem full_bounds {owner : IU1635.Gates θ ν} (hP : Protects Pr V ν)
    (hSize : ∀ i : V, #(Iio i) ≤ ν)
    (hCC : owner.CC)
    (F : V → PosetRO owner.Full)
    (hDis : ∀ x y, x ≠ y → Disjoint (F x) (F y)) (p₀ : Pr) (base : V) :
    ∃ p ≤ p₀, ∃ b : V, ∀ z > b, condition p ≤ (possible (F z))ᶜ := by
  classical
  let T (x : V) := possible (F x)
  by_contra! hn
  have hUnb (b : V) : condition p₀ ≤ ⨆ x : Ioi b, T x.val := by
    rw [condition_le_iff,roSet_iSup]
    intro r hr
    have hNo : ¬ condition r ≤ (⨆ x : Ioi b, T x.val)ᶜ := by
      intro h
      obtain ⟨z,hz,hnz⟩ := hn r hr b
      exact hnz (h.trans (compl_le_compl (le_iSup_of_le (⟨z,hz⟩ : Ioi b) le_rfl)))
    rw [condition_le_iff] at hNo
    let W : B := ⨆ x : Ioi b, T x.val
    change r ∉ ((W : LowerSet Pr)ᶜ) at hNo
    have hNeg := (lower_mem_hnot (W : LowerSet Pr) r).not.mp hNo
    push Not at hNeg
    obtain ⟨s,hs,hsT⟩ := hNeg
    have hRead : condition s ≤ W := (condition_le_iff s W).2 hsT
    obtain ⟨t,ht,x,hx⟩ := condition_choose (D := fun x : Ioi b => T x.val) hRead
    exact ⟨t,ht.trans hs,x,(condition_le_iff _ _).1 hx⟩
  let D (i x : V) := namedIncreasingRead T i x
  have hD (i : V) : condition p₀ ≤ ⨆ x, D i x := namedIncreasingRead_total hP hSize T p₀ base hUnb i
  let A (i : V) (g : U) := ⨆ x, D i x ⊓ fullGate (F x) g
  have hTot (i : V) : condition p₀ ≤ ⨆ g, A i g ⊓ owner.live g := by
    apply (hD i).trans
    apply iSup_le
    intro x
    have h := namedIncreasingRead_le T i x
    change D i x ≤ ⨆ g : U, fullGate (F x) g at h
    rw [← inf_eq_left.2 h,inf_iSup_eq]
    apply iSup_le
    intro g
    exact le_iSup_of_le g (le_inf (le_iSup (fun x => D i x ⊓ fullGate (F x) g) x)
      (inf_le_right.trans (gate_live (F x) g)))
  obtain ⟨r,hr,i,j,hij,g,h,w,hwg,hwh,hRead⟩ := hCC A p₀ hTot
  obtain ⟨s,hs,x,hx⟩ := condition_choose (show condition r ≤ A i g from hRead.trans (inf_le_left.trans inf_le_left))
  obtain ⟨t,ht,y,hy⟩ := condition_choose (show condition s ≤ A j h from
    (condition_mono hs).trans (hRead.trans (inf_le_left.trans inf_le_right)))
  have h1 := (condition_mono ht).trans hx
  have hlt : x < y := by
    apply lt_of_not_ge
    intro hn
    have hd := namedIncreasingRead_increasing T hij hn
    exact roSet_bot t ((condition_le_iff _ _).1 ((le_inf (h1.trans inf_le_left)
      (hy.trans inf_le_left)).trans (disjoint_iff_inf_le.1 hd)))
  exact roSet_bot t ((condition_le_iff _ _).1
    ((le_inf (le_inf (h1.trans inf_le_right) (hy.trans inf_le_right))
        ((condition_mono (ht.trans hs)).trans (hRead.trans inf_le_right))).trans
      (disjoint_gates (hDis x y hlt.ne) hwg hwh)))

set_option maxHeartbeats 1400000 in
theorem full_protects {owner : IU1635.Gates θ ν} (hP : Protects Pr V ν)
    (hSize : ∀ i : V, #(Iio i) ≤ ν)
    (hCC : owner.CC)
    (base : V) : Protects owner.Full V ν := by
  intro I hI F _ hDis
  let E (i : I) (b : V) : B := (⨆ x : Ioi b, possible (F i x.val))ᶜ
  have hE (i : I) : (⨆ b, E i b) = ⊤ := by
    apply eq_top_of_all_roSet
    intro p
    apply (roSet_iSup _ _).2
    intro r hr
    obtain ⟨s,hs,b,hb⟩ := full_bounds hP hSize hCC (F i) (hDis i) r base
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
  let w' : owner.Full := ⟨(a,w.val.2),fun _ _ => mem_univ _,live_move w.property.2 ha⟩
  have hw' : w' ≤ w := ⟨ha,le_rfl⟩
  have hw'' := ((CofEvent F : PosetRO owner.Full) :
    LowerSet owner.Full).lower hw' hw
  have hPos : condition w' ≤ ⨆ i : I, ⨆ x : Ioi b, F i x.val :=
    (condition_le_iff _ _).2 ((roSet_iInf _ _).1 hw'' b)
  obtain ⟨s,hs,i,hi⟩ := condition_choose hPos
  obtain ⟨t,ht,x,hx⟩ := condition_choose hi
  have hTrue := possible_pos t hx
  have hta : t.val.1 ≤ a := by
    exact (ht.trans hs).1
  have hn : condition t.val.1 ≤ (possible (F i x.val))ᶜ :=
    ((condition_mono hta).trans (hBound i)).trans
      (compl_le_compl (le_iSup (fun x : Ioi b => possible (F i x.val)) x))
  exact (incompatible_decided_signs t.val.1 (possible (F i x.val)) hTrue hn).elim

/-- The GCH hypothesis on the ground cardinals supplies protection for
the preparation. The activated chain condition then passes it to the full order. -/
theorem full_protects_gch {owner : IU1635.Gates θ ν} (hν : ν.IsRegular)
    (gch : ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → (2 : Cardinal) ^ κ = succ κ)
    (hCC : owner.CC) : Protects owner.Full (Stage (succ ν)) ν :=
  full_protects
    (coherent_preparation_middle_protection_gch hν (fun b hb _ => gch b hb))
    (fun i => Order.le_of_lt_succ (DeltaCount.stage_initial_small i)) hCC
    (Ordinal.ToType.mk ⟨0, (Cardinal.isRegular_succ hν.aleph0_le).ord_pos⟩)

#print axioms full_protects
#print axioms full_protects_gch
end IU.Model1636
