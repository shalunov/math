import IU1635Dense

/-! A local bound for disjoint decisions. The length can be Λ or Λ⁺.
The ordered reads come from the actual signed forcing development. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1635
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows
open DeltaCount (Stage)
variable {Λ θ ν : Cardinal.{u}}
open ShelahActual
local notation "V" => Stage (succ ν)
local notation "T" => Stage θ
local notation "P" => Prep θ ν
local notation "B" => PosetRO P
local notation "Atom" => ExactAtom V
namespace Gates
variable {g : Gates θ ν}


def insert (p : P) (d : Data θ ν) (hl : g.Legal p d) : g.Full :=
  ⟨(p,d),fun _ _ => mem_univ _,hl⟩

theorem reduce_prep (s : g.Full) {p : P} (hp : p ≤ s.val.1) :
    ∃ r ≤ s, r.val.1 = p := ⟨insert _ _ (lower_prep s.property.2 hp),⟨hp,le_rfl⟩,rfl⟩

set_option maxHeartbeats 1000000 in
theorem bounds {Z : Type u} [LinearOrder Z] [WellFoundedLT Z] {δ : Cardinal.{u}}
    (hp : Protects P Z δ) (hs : ∀ i : Z, #(Iio i) ≤ δ) (e : V ↪ Z)
    (cc : g.CC) (D : Z → PosetRO g.Full) (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (p : P) (base : Z) :
    ∃ q ≤ p, ∃ b : Z, ∀ z > b, ∀ w : g.Full, w.val.1 ≤ q → ¬ condition w ≤ D z := by
  classical
  let U (z : Z) := {w : g.Full // condition w ≤ D z}
  let F (z : Z) : B := ⨆ w : U z, condition w.val.val.1
  by_contra! hn
  have hu (b : Z) : condition p ≤ ⨆ x : Ioi b, F x.val := by
    rw [condition_le_iff,roSet_iSup]
    intro q hq
    obtain ⟨z,hz,w,hw,hD⟩ := hn q hq b
    exact ⟨w.val.1,hw,⟨z,hz⟩,(condition_le_iff _ _).mp
      (show condition w.val.1 ≤ F z from le_iSup_of_le (⟨w,hD⟩ : U z) le_rfl)⟩
  let R (i : V) := namedIncreasingRead F (e i)
  let A (i : V) (d : Data θ ν) :=
    ⨆ z : Z, ⨆ w : {w : U z // w.val.val.2 = d}, R i z ⊓ condition w.val.val.val.1
  have ht (i : V) : condition p ≤ ⨆ d, A i d ⊓ g.live d := by
    apply (namedIncreasingRead_total hp hs F p base hu (e i)).trans
    apply iSup_le
    intro z
    have h : R i z ≤ ⨆ w : U z, condition w.val.val.1 := namedIncreasingRead_le F (e i) z
    change R i z ≤ _
    rw [← inf_eq_left.mpr h,inf_iSup_eq]
    apply iSup_le
    intro w
    exact le_iSup_of_le w.val.val.2 (le_inf (le_iSup_of_le z (le_iSup_of_le ⟨w,rfl⟩ le_rfl))
      (inf_le_right.trans (live_of_legal w.val.property.2)))
  have read {i d q} (ha : condition q ≤ A i d) :
      ∃ r ≤ q, ∃ z, ∃ w : U z, w.val.val.2 = d ∧ condition r ≤ R i z ∧ r ≤ w.val.val.1 := by
    obtain ⟨t,ht,z,hz⟩ := condition_choose ha
    obtain ⟨u,hu,w,hw⟩ := condition_choose hz
    obtain ⟨r,hr,hr'⟩ := (lower_mem_double _ _).mp
      ((condition_le_iff _ _).mp (hw.trans inf_le_right)) u le_rfl
    exact ⟨r,hr.trans (hu.trans ht),z,w.val,w.property,
      (condition_mono hr).trans (hw.trans inf_le_left),hr'⟩
  obtain ⟨r,_,i,j,hij,d,f,a,had,haf,hr⟩ := cc A p ht
  obtain ⟨s,hs,x,w,hw,hx,hsw⟩ := read (i := i) (d := d) (hr.trans (inf_le_left.trans inf_le_left))
  obtain ⟨t,ht,y,v,hv,hy,htv⟩ := read (i := j) (d := f)
    ((condition_mono hs).trans (hr.trans (inf_le_left.trans inf_le_right)))
  have hne : x ≠ y := by
    rintro rfl
    rcases (e.injective.ne hij.ne).lt_or_gt with h|h
    · exact no_bottom t ((le_inf ((condition_mono ht).trans hx) hy).trans
        (namedIncreasingRead_increasing F h le_rfl).le_bot)
    · exact no_bottom t ((le_inf hy ((condition_mono ht).trans hx)).trans
        (namedIncreasingRead_increasing F h le_rfl).le_bot)
  obtain ⟨q,hq,hl⟩ := refine_live ((condition_mono (ht.trans hs)).trans (hr.trans inf_le_right))
  have hlw : insert _ _ hl ≤ w.val := ⟨hq.trans (ht.trans hsw),hw.symm ▸ had⟩
  have hlv : insert _ _ hl ≤ v.val := ⟨hq.trans htv,hv.symm ▸ haf⟩
  exact no_bottom _ ((le_inf ((condition_mono hlw).trans w.property)
    ((condition_mono hlv).trans v.property)).trans (hd x y hne).le_bot)

local notation "Z" => Stage (succ (succ ν))
theorem combined_cc (h : Hyp (succ ν) θ ν) (cc : g.CC) :
    DeltaCount.ChainCondition (succ (succ ν)) (@SparseNames.Compatible g.Full _) := by
  classical
  let hr := isRegular_succ h.omega
  let : NoMaxOrder Z := Cardinal.noMaxOrder hr.aleph0_le
  apply DeltaCount.cc_of_stage
  intro f
  by_contra! hn
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp
    (((mk_ord_toType _).trans_le (lt_succ (succ ν)).le).trans_eq (mk_ord_toType _).symm)
  let base := Classical.choice (stage_nonempty_of_regular hr)
  let R (q : P) := ∃ b : Z, ∀ z > b, ∀ w : g.Full,
    w.val.1 ≤ q → ¬ condition w ≤ condition (f z)
  have hr' : SparseNames.DenseBelow R :=
    fun p => bounds (prep_protects h hr (lt_succ _))
      (fun i => lt_succ_iff.mp (DeltaCount.stage_initial_small i)) e cc
      (fun z => condition (f z)) (fun i j ne => condition_disjoint_of_incompatible (hn i j ne)) p base
  obtain ⟨A,hA,hAnti,hMax⟩ := SparseNames.exists_deciding_antichain R hr'
  have hsm := prep_cc h A hAnti
  let b (p : A) := (hA p.val p.property).choose
  obtain ⟨a,ha⟩ : BddAbove (range b) :=
    BddAbove.of_not_isCofinal fun hh =>
      ((Cardinal.mk_range_le.trans_lt hsm).trans_eq (DeltaCount.stage_cof hr).symm).not_ge (cof_le hh)
  obtain ⟨i,hi⟩ := exists_gt a
  obtain ⟨q,hq,r,hr1,hr2⟩ := hMax (f i).val.1
  obtain ⟨s,hs,hs'⟩ := reduce_prep (f i) hr1
  exact (hA q hq).choose_spec i ((ha (mem_range_self ⟨q,hq⟩)).trans_lt hi) s
    (hs'.trans_le hr2) (condition_mono hs)

end Gates
end IU1635
