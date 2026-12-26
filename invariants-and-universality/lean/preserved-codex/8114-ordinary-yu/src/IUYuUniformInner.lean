import IUYuFiberCodes

open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode originalFairPrefix844)
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeNat tapeOracle ActualTuringLe)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness

namespace InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
noncomputable section
open scoped Classical

open Filter Topology
universe u
variable {X : Type u} [MeasurableSpace X]
abbrev fiber (P : Set (X × Tape)) (x : X) := Prod.mk x ⁻¹' P

/-- Uniform approximation on every fiber with no probability on the base. -/
def Approx (P : Set (X × Tape)) : Prop :=
  ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ K : Set (X × Tape), Field K ∧ K ⊆ P ∧
    ∀ x, fairHaar (fiber (P \ K) x) < ε

variable {S : ℕ → Set (X × Tape)}
theorem approx_of_field {K : Set (X × Tape)} (hk : Field K) : Approx K := by
  intro ε hε
  exact ⟨K,hk,Subset.rfl,fun x => by simpa [fiber] using (pos_of_ne_zero hε)⟩

theorem approx_inter (h : ∀ n, Approx (S n)) : Approx (⋂ n, S n) := by
  intro ε hε
  obtain ⟨δ,dpos,dsum⟩ := ENNReal.exists_pos_sum_of_countable' hε ℕ
  choose K hk sub err using fun n => h n (δ n) (dpos n).ne'
  refine ⟨⋂ n, K n,Field.interSeq hk,iInter_mono sub,fun x => ?_⟩
  have hs : fiber ((⋂ n, S n) \ ⋂ n, K n) x ⊆ ⋃ n, fiber (S n \ K n) x := by
    rintro y ⟨hy,hn⟩
    rw [mem_iInter,not_forall] at hn
    obtain ⟨n,hny⟩ := hn
    exact mem_iUnion.mpr ⟨n,mem_iInter.mp hy n,hny⟩
  exact ((measure_mono hs).trans (measure_iUnion_le _)).trans_lt
    ((ENNReal.tsum_le_tsum (fun n => (err n x).le)).trans_lt dsum)

theorem choose_initial (K : ℕ → Set (X × Tape)) (hk : ∀ n, Field (K n))
    (sub : ∀ n, K n ⊆ S n) {ε : ℝ≥0∞} (r : X → ℕ) (mr : Measurable r)
    (err : ∀ x, fairHaar (fiber ((⋃ n, S n) \ accumulate K (r x)) x) < ε) :
    ∃ L : Set (X × Tape), Field L ∧ L ⊆ ⋃ n, S n ∧
      ∀ x, fairHaar (fiber ((⋃ n, S n) \ L) x) < ε := by
  refine ⟨_,Field.selectRow (Field.initial hk) mr,?_,err⟩
  intro p hp
  obtain ⟨n,_,hn⟩ := mem_iUnion₂.mp (show p ∈ accumulate K (r p.1) from hp)
  exact mem_iUnion.mpr ⟨n,sub n hn⟩

theorem approx_union (ms : ∀ n, MeasurableSet (S n)) (h : ∀ n, Approx (S n)) :
    Approx (⋃ n, S n) := by
  intro ε hε
  obtain ⟨δ,dpos,dsum⟩ := ENNReal.exists_pos_sum_of_countable' hε ℕ
  choose K hk sub err using fun n => h n (δ n) (dpos n).ne'
  let P := ⋃ n, S n
  let D := fun n => P \ accumulate K n
  have mD (n) : MeasurableSet (D n) :=
    (MeasurableSet.iUnion ms).diff (Field.initial hk n).meas
  have ex (x : X) : ∃ n, fairHaar (fiber (D n) x) < ε := by
    have hs : (⋂ n, fiber (D n) x) ⊆ ⋃ n, fiber (S n \ K n) x := by
      intro y hy
      have hy' := mem_iInter.mp hy
      obtain ⟨n,hn⟩ := mem_iUnion.mp (hy' 0).1
      exact mem_iUnion.mpr ⟨n,hn,fun hj => (hy' n).2 (mem_iUnion₂.mpr ⟨n,le_rfl,hj⟩)⟩
    have ht : fairHaar (⋂ n, fiber (D n) x) < ε :=
      ((measure_mono hs).trans (measure_iUnion_le _)).trans_lt
        ((ENNReal.tsum_le_tsum (fun n => (err n x).le)).trans_lt dsum)
    have hd : Antitone (fun n => fiber (D n) x) :=
      fun _ _ hle _ h => ⟨h.1,fun g => h.2 (monotone_accumulate hle g)⟩
    have lim := tendsto_measure_iInter_atTop (μ:=fairHaar) (s:=fun n => fiber (D n) x)
      (fun n => ((mD n).preimage (measurable_const.prodMk measurable_id)).nullMeasurableSet)
      hd ⟨0,measure_ne_top _ _⟩
    exact (lim.eventually (gt_mem_nhds ht)).exists
  let r := fun x => Nat.find (ex x)
  have mr : Measurable r := measurable_find ex fun n =>
    measurableSet_lt (measurable_measure_prodMk_left (ν:=fairHaar) (mD n)) measurable_const
  exact choose_initial K hk sub r mr (fun x => Nat.find_spec (ex x))

theorem field_fst {A : Set X} (ma : MeasurableSet A) :
    Field (Prod.fst ⁻¹' A : Set (X × Tape)) :=
  ⟨fun _ => Aᶜ,fun _ => univ,fun _ => ma.compl,fun _ => isOpen_univ,
    fun _ _ => by simp⟩

theorem approx_snd {V : Set Tape} (mv : MeasurableSet V) :
    Approx (Prod.snd ⁻¹' V : Set (X × Tape)) := by
  intro ε hε
  obtain ⟨K,hK,cl,hm⟩ := mv.exists_isClosed_sdiff_lt (measure_ne_top fairHaar _) hε
  refine ⟨Prod.snd ⁻¹' K,?_,preimage_mono hK,fun _ => hm⟩
  exact ⟨fun _ => univ,fun _ => Kᶜ,fun _ => MeasurableSet.univ,fun _ => cl.isOpen_compl,
    fun _ _ => by simp⟩

@[instance_reducible] def approximable (X : Type u) [MeasurableSpace X] : MeasurableSpace (X × Tape) where
  MeasurableSet' P := MeasurableSet P ∧ Approx P ∧ Approx Pᶜ
  measurableSet_empty := by
    have h : ∀ A : Set X, MeasurableSet A → Approx (Prod.fst ⁻¹' A : Set (X × Tape)) :=
      fun _ m => approx_of_field (field_fst m)
    exact ⟨MeasurableSet.empty,h ∅ MeasurableSet.empty,h ∅ᶜ MeasurableSet.empty.compl⟩
  measurableSet_compl P hp :=
    ⟨hp.1.compl,hp.2.2,by rw [compl_compl]; exact hp.2.1⟩
  measurableSet_iUnion S hs :=
    ⟨MeasurableSet.iUnion fun n => (hs n).1,
     approx_union (fun n => (hs n).1) (fun n => (hs n).2.1),
     by rw [compl_iUnion]; exact approx_inter fun n => (hs n).2.2⟩

theorem all_approx {P : Set (X × Tape)} (mp : MeasurableSet P) : Approx P := by
  have hle : (inferInstance : MeasurableSpace (X × Tape)) ≤ approximable X := by
    apply sup_le
    · rintro _ ⟨A,ma,rfl⟩
      exact ⟨ma.preimage measurable_fst,approx_of_field (field_fst ma),
        approx_of_field (field_fst ma.compl)⟩
    · rintro _ ⟨V,mv,rfl⟩
      exact ⟨mv.preimage measurable_snd,approx_snd mv,approx_snd mv.compl⟩
  exact (hle _ mp).2.1

theorem positive_codes : PositiveTreeCodes.{u} := by
  intro X _ _ P mp hp
  choose K hk sub err using fun n : ℕ => all_approx mp (n : ℝ≥0∞)⁻¹
    (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n))
  have ex (x : X) : ∃ n, 0 < fairHaar (fiber (K n) x) := by
    obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt (hp x).ne'
    refine ⟨n, pos_of_ne_zero fun h0 => ?_⟩
    have hlt := (err n x).trans hn
    have hm : MeasurableSet (fiber (K n) x) :=
      (hk n).meas.preimage (measurable_const.prodMk measurable_id)
    rw [fiber,preimage_sdiff,measure_sdiff (preimage_mono (sub n)) hm.nullMeasurableSet
      (measure_ne_top _ _),show fairHaar (Prod.mk x ⁻¹' K n) = 0 from h0,tsub_zero] at hlt
    exact lt_irrefl _ hlt
  let r := fun x => Nat.find (ex x)
  have mr : Measurable r := measurable_find ex fun n =>
    measurableSet_lt measurable_const (measurable_measure_prodMk_left (ν:=fairHaar) (hk n).meas)
  obtain ⟨h,mh,eh⟩ := (Field.selectRow hk mr).asTree
  refine ⟨h,mh,fun x => ?_⟩
  rw [eh]
  exact ⟨Nat.find_spec (ex x),fun _ hy => sub (r x) hy⟩

end
end InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
