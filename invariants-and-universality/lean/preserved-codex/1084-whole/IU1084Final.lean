import IU1084Bridge

/-! # Theorem 10.8.4. Reverse inclusion over one random ground

The updated iteration uses a ground zero-section test and a coded
substitution in the actual random extension. For the unchanged poset,
the same test reads the Haar mass of a translated incidence section.
At a fixed random parameter this gives dense requirements on the old
carrier. A decreasing sequence also meets the extension's dense sets
and decides every ground code. Its point has exactly the required filter.

All previous comparison, disintegration and preservation proofs enter
through IU1084Bridge. The concluding application has no poset hypotheses.
-/

/- SectionReader -/
noncomputable section
namespace IU1084.Final
open IUActualGroundForcing IU1082 ZFSet IU16410
open MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar fairHaar_translate)
open Laws
open scoped Classical ENNReal Topology
variable {V N : ZFSet.{0}} {d r z : Cantor}
open InvariantsUniversality.Chapter8.MissingMass (split join join_split split_continuous split_fair_independent join_continuous)

theorem zeroReader (h : Ground V) (S : RandomModel V) {a : Code} (ha : a.raw ∈ V) :
    ∃ b : Code, b.raw ∈ V ∧ ∀ y, y ∈ b.denote ↔ fairHaar (Heights.slice a y) = 0 := by
  obtain ⟨_,I,t⟩ := LexCuts.exists_internal h S (Bridge.symmetry h)
  exact Heights.zero_code Bridge.measures h S (Bridge.symmetry h) I t ha

theorem nullSections_ae (c : Code) (hc : fairHaar c.denote = 0) :
    ∀ᵐ y ∂fairHaar, fairHaar (Heights.slice c y) = 0 := by
  have mp : fairHaar.map split = fairHaar.prod fairHaar := split_fair_independent
  have h : (fairHaar.prod fairHaar) (join ⁻¹' c.denote) = 0 := by
    rw [← mp,Measure.map_apply split_continuous.measurable
      (join_continuous.measurable c.measurable),Set.preimage_preimage]
    simpa only [join_split,Set.preimage_id'] using hc
  exact Measure.measure_ae_null_of_prod_null h

theorem nullSection (h : Ground V) (S : RandomModel V) (hd : d ∈ R V)
    {c : Code} (hc : c.raw ∈ V) (h0 : fairHaar c.denote = 0) :
    fairHaar (Heights.slice c d) = 0 := by
  obtain ⟨b,hb,t⟩ := zeroReader h S hc
  have k : fairHaar b.neg.denote = 0 := by
    rw [Code.denote]
    exact ae_iff.mp ((nullSections_ae c h0).mono fun y hy => (t y).mpr hy)
  exact (t d).mp (not_not.mp (hd _ (S.neg_mem hb) k))

theorem emptyMem (h : Ground V) : Code.empty.raw ∈ V :=
  (Bridge.stage h).meet_mem (a := Code.bit 0) (h.num 0)
    ((Bridge.stage h).neg_mem (c := Code.bit 0) (h.num 0))

def fixedBits (d : Cantor) (n : ℕ) : Code :=
  if n % 2 = 0 then (if d (n/2) then Code.empty.neg else Code.empty)
  else Code.bit (n/2)

theorem fixed_eval (d z : Cantor) : evaluate (fixedBits d) z = weave d z := by
  funext n
  apply Bool.eq_iff_iff.mpr
  by_cases he : n % 2 = 0
  · cases e : d (n/2) <;> simp [evaluate,fixedBits,he,weave,e,Code.denote,Code.denote_empty]
  · simp [evaluate,fixedBits,he,weave,Code.denote]

def spec (N O D G T F n e : ZFSet.{0}) :=
  ∃ i ∈ O, ∃ w ∈ N, pair i w ∈ G ∧
    ((w = n ∧ ((i ∈ D ∧ e = pair n T) ∨ (i ∉ D ∧ e = pair n F))) ∨
     (NextSet N w n ∧ e = pair n i))

theorem spec_iff (h : Ground N) (d : Cantor) (n : ℕ) (e : ZFSet.{0}) :
    spec N ZFSet.omega (real d) (graph fun i => nat (2*i)) Code.empty.neg.raw
      Code.empty.raw (nat n) e ↔ e = pair (nat n) (fixedBits d n).raw := by
  constructor
  · rintro ⟨i,hi,w,_,r,k⟩
    obtain ⟨i,rfl⟩ := (omega_iff _).mp hi
    obtain rfl := (mem_graph _ _ _).mp r
    rcases k with ⟨he,hh⟩|⟨he,hh⟩
    · obtain rfl := nat_injective he
      rw [mem_real] at hh
      rcases hh with ⟨p,rfl⟩|⟨p,rfl⟩ <;> simp [fixedBits,p]
    · obtain rfl := (next_num h _ _).mp he
      simpa [fixedBits,show (2*i+1)/2 = i by omega,Code.raw] using hh
  · rintro rfl
    rcases show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega with e|e
    · refine ⟨_,nat_omega (n/2),_,h.num _,(mem_graph _ _ _).mpr rfl,.inl ⟨congrArg nat e.symm,?_⟩⟩
      by_cases g : d (n/2) = true
      · exact .inl ⟨(mem_real _ _).mpr g,by simp [fixedBits,show n%2=0 by omega,g]⟩
      · exact .inr ⟨fun k => g ((mem_real _ _).mp k),by simp [fixedBits,show n%2=0 by omega,g]⟩
    · exact ⟨_,nat_omega (n/2),_,h.num _,(mem_graph _ _ _).mpr rfl,
        .inr ⟨(next_num h _ _).mpr e,by simp [fixedBits,show n%2≠0 by omega,Code.raw]⟩⟩

theorem fixed_coded (h : Ground N) (hd : real d ∈ N) : Coded N (fixedBits d) := by
  apply h.formGraph _ (P := spec N ZFSet.omega (real d) (graph fun i => nat (2*i))
    Code.empty.neg.raw Code.empty.raw)
  · apply h.replacement (Q := fun s => spec N (s 2).val (s 3).val (s 4).val
      (s 5).val (s 6).val (s 1).val (s 0).val)
      (push ⟨_,h.infinity⟩ (push ⟨_,hd⟩ (push ⟨_,h.double⟩
        (push ⟨_,(Bridge.stage h).neg_mem (emptyMem h)⟩ (fun _ => ⟨_,emptyMem h⟩)))))
    · unfold spec NextSet
      first_order h
    · exact fun _ _ => Iff.rfl
  · intro n
    unfold fixedBits
    split
    · split
      · exact (Bridge.stage h).neg_mem (emptyMem h)
      · exact emptyMem h
    · exact h.num _
  · exact fun n e _ => spec_iff h d n e

theorem sectionCode (h : Ground N) (hd : real d ∈ N) {a : Code} (ha : a.raw ∈ N) :
    ∃ b : Code, b.raw ∈ N ∧ b.denote = Heights.slice a d := by
  obtain ⟨b,hb,t⟩ := pull_codes Bridge.tables Bridge.symmetry h _ (fixed_coded h hd) a ha
  exact ⟨b,hb,t.trans (Set.ext fun z => by rw [Set.mem_preimage,fixed_eval]; rfl)⟩

theorem updated : UpdatedNullSections := by
  intro V h S d hd c hc h0
  obtain ⟨b,hb,t⟩ := sectionCode (h.extension Bridge.randomPreservation S hd)
    (S.self_mem hd) (S.ground_subset hd hc)
  exact ⟨b,hb,t.symm ▸ nullSection h S hd hc h0,fun z hz => t.symm ▸
    (show z ∈ Heights.slice c d from hz)⟩

end IU1084.Final
end

/- HaarOverlap -/
noncomputable section
namespace IU1084.Final
open IUActualGroundForcing IU1082 ZFSet IU16410
open MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar fairHaar_translate)
open Laws
open scoped Classical ENNReal Topology
variable {V N : ZFSet.{0}} {d r z : Cantor}

open InvariantsUniversality.Chapter4.Eggleston hiding Cantor

def mixBits (x y : Cantor) : Cantor := fun i => Bool.xor (x i) (y i)

theorem cancelBits (x y : Cantor) : mixBits x (mixBits x y) = y := by
  funext i
  unfold mixBits
  cases x i <;> cases y i <;> rfl

theorem continuousBits : Continuous (fun p : Cantor × Cantor => mixBits p.1 p.2) := by
  apply continuous_pi
  intro i
  have hi : Continuous (fun p : Cantor × Cantor => (p.1 i,p.2 i)) :=
    ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)
  exact (continuous_of_discreteTopology (f := fun p : Bool × Bool => Bool.xor p.1 p.2)).comp hi

theorem measurableBits (x : Cantor) : Measurable (mixBits x) :=
  continuousBits.measurable.comp (measurable_const.prodMk measurable_id)

theorem translate (x : Cantor) {E : Set Cantor} (he : MeasurableSet E) :
    fairHaar (mixBits x ⁻¹' E) = fairHaar E := by
  have k : mixBits x = (fun y i => if x i then !y i else y i) := by
    funext y i
    unfold mixBits
    cases x i <;> cases y i <;> rfl
  rw [← Measure.map_apply (measurableBits x) he,k,fairHaar_translate]

theorem highDensity {B : Set Cantor} (mb : MeasurableSet B) (hb : fairHaar B ≠ 0) :
    ∃ x : Cantor, ∀ᶠ n in atTop,
      (3/4 : ℝ) * fairHaar.real (PiNat.cylinder x n) <
        fairHaar.real (PiNat.cylinder x n ∩ B) := by
  obtain ⟨x,hx,t⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hb
    (ae_restrict_of_ae (haar_dyadic_density_ae B mb))
  rw [Set.indicator_of_mem hx,Pi.one_apply] at t
  refine ⟨x,?_⟩
  filter_upwards [t.eventually (lt_mem_nhds (show (3/4 : ℝ) < 1 by norm_num))] with n hn
  change 3/4 < cantorPrefixObservations.density fairHaar B n x at hn
  rw [PrefixObservations.density,cantorPrefixObservations_cell] at hn
  exact (lt_div_iff₀ (ENNReal.toReal_pos (haar_cylinder_ne_zero n x) (measure_ne_top _ _))).mp hn

theorem moveCylinder (x y u : Cantor) (n : ℕ) (hu : u ∈ PiNat.cylinder (mixBits x y) n) :
    mixBits u ⁻¹' PiNat.cylinder y n = PiNat.cylinder x n := by
  ext a
  simp only [Set.mem_preimage,PiNat.mem_cylinder_iff]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  change Bool.xor (u i) (a i) = y i ↔ a i = x i
  rw [PiNat.mem_cylinder_iff.mp hu i hi]
  unfold mixBits
  cases x i <;> cases y i <;> cases a i <;> decide

theorem positiveOverlap {B q : Set Cantor} (mb : MeasurableSet B) (mq : MeasurableSet q)
    (hb : fairHaar B ≠ 0) (hq : fairHaar q ≠ 0) :
    ∃ x : Cantor, ∃ n, ∀ u ∈ PiNat.cylinder x n, fairHaar (B ∩ mixBits u ⁻¹' q) ≠ 0 := by
  obtain ⟨x,hx⟩ := highDensity mb hb
  obtain ⟨y,hy⟩ := highDensity mq hq
  obtain ⟨n,h1,h2⟩ := (hx.and hy).exists
  refine ⟨mixBits x y,n,?_⟩
  intro u hu hn
  let C := PiNat.cylinder x n
  let X := C ∩ B
  let Y := C ∩ mixBits u ⁻¹' q
  have hy' : fairHaar.real Y = fairHaar.real (PiNat.cylinder y n ∩ q) := by
    unfold Y C Measure.real
    rw [← translate u (((PiNat.isOpen_cylinder (fun _ => Bool) y n).measurableSet).inter mq),
      Set.preimage_inter,moveCylinder x y u n hu]
  have he : fairHaar.real (PiNat.cylinder y n) = fairHaar.real C :=
    congrArg ENNReal.toReal (haar_cylinder_eq n y x)
  rw [← hy',he] at h2
  have mY : MeasurableSet Y := ((PiNat.isOpen_cylinder (fun _ => Bool) x n).measurableSet).inter
    (measurableBits u mq)
  have add := measureReal_union_add_inter (μ := fairHaar) (s := X) mY
  have le := measureReal_mono (μ := fairHaar)
    (show X ∪ Y ⊆ C from Set.union_subset Set.inter_subset_left Set.inter_subset_left)
  have h0 : fairHaar (X ∩ Y) = 0 :=
    measure_mono_null (t := B ∩ mixBits u ⁻¹' q) (fun _ h => ⟨h.1.2,h.2.2⟩) hn
  rw [show fairHaar.real (X ∩ Y) = 0 by simp [Measure.real,h0]] at add
  change (3/4 : ℝ) * fairHaar.real C < fairHaar.real X at h1
  linarith [measureReal_nonneg (μ := fairHaar) (s := C)]

/-- Fubini on the single translated incidence set. The same Haar measure
is used on each coordinate, before and after exchanging the sections. -/
theorem bad_null {B q U : Set Cantor} (mb : MeasurableSet B) (mq : MeasurableSet q)
    (mu : MeasurableSet U) (hq : fairHaar q ≠ 0)
    (dense : ∀ x : Cantor, ∀ n, fairHaar (PiNat.cylinder x n ∩ U) ≠ 0)
    (bad : ∀ y ∈ B, fairHaar (q ∩ mixBits y ⁻¹' U) = 0) : fairHaar B = 0 := by
  let E := {p : Cantor × Cantor | p.1 ∈ B ∧ p.2 ∈ U ∧ mixBits p.1 p.2 ∈ q}
  have mE : MeasurableSet E := (measurable_fst mb).inter
    ((measurable_snd mu).inter (continuousBits.measurable mq))
  have e0 : (fairHaar.prod fairHaar) E = 0 := by
    apply Measure.measure_prod_null_of_ae_null mE
    apply Eventually.of_forall
    intro y
    change fairHaar (Prod.mk y ⁻¹' E) = 0
    by_cases hy : y ∈ B
    · have t := (translate y (mq.inter (measurableBits y mu))).trans (bad y hy)
      apply measure_mono_null _ t
      intro u hu
      exact ⟨hu.2.2,show mixBits y (mixBits y u) ∈ U by rw [cancelBits]; exact hu.2.1⟩
    · exact measure_mono_null (t := ∅) (fun _ h => (hy h.1).elim) (measure_empty)
  have e1 : (fairHaar.prod fairHaar) (Prod.swap ⁻¹' E) = 0 := by
    rw [← Measure.map_apply measurable_swap mE,Measure.prod_swap,e0]
  by_contra hn
  obtain ⟨x,n,p⟩ := positiveOverlap mb mq hn hq
  obtain ⟨u,⟨hu,tu⟩,au⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (dense x n)
    (ae_restrict_of_ae (Measure.measure_ae_null_of_prod_null e1))
  apply p u hu
  apply measure_mono_null _ au
  intro y hy
  have k : mixBits y u = mixBits u y := by
    funext i
    unfold mixBits
    cases y i <;> cases u i <;> rfl
  exact ⟨hy.1,tu,k.symm ▸ (show mixBits u y ∈ q from hy.2)⟩

end IU1084.Final
end

/- Rosters -/
noncomputable section
namespace IU1084.Final
open IUActualGroundForcing IU1082 ZFSet IU16410
open MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar fairHaar_translate)
open Laws
open scoped Classical ENNReal Topology
variable {V N : ZFSet.{0}} {d r z : Cantor}
open Bridge.Words (enumerate onto strings cylinders cone_eq weight)
open IU1083 (cylinderCode)
variable {D : Set String₂}

theorem stringInj : Function.Injective stringCode := by
  intro s t he
  obtain ⟨u,hu⟩ := (code_prefix s t).mp (fun _ hs => he ▸ hs)
  obtain ⟨v,hv⟩ := (code_prefix t s).mp (fun _ ht => he.symm ▸ ht)
  exact (show s <+: t from ⟨u,hu.symm⟩).eq_of_length_le
    (show t <+: s from ⟨v,hv.symm⟩).length_le

theorem rosterMem (D : Set String₂) (s : String₂) : stringCode s ∈ rosterCode D ↔ s ∈ D := by
  rw [rosterCode,mem_range]
  exact ⟨fun ⟨u,e⟩ => stringInj e ▸ u.property,fun hs => ⟨⟨s,hs⟩,rfl⟩⟩

theorem rosterInj : Function.Injective rosterCode := by
  intro A B e
  ext s
  rw [← rosterMem,← rosterMem,e]

def opens (D : Set String₂) : Set Cantor := {z | ∃ s ∈ D, z ∈ cone s}

theorem meets_of_mem (hz : z ∈ opens D) : ∃ n, headBits z n ∈ D := by
  obtain ⟨s,hs,hz⟩ := hz
  have e : headBits z s.length = s := by
    apply List.ext_getElem (by simp [headBits])
    intro i _ hi
    simpa [headBits] using hz i hi
  exact ⟨_,e.symm ▸ hs⟩

theorem dense_mass (hd : denseOpen D) (x : Cantor) (n : ℕ) :
    fairHaar (PiNat.cylinder x n ∩ opens D) ≠ 0 := by
  obtain ⟨s,hs,u,hu⟩ := hd.1 (headBits x n)
  have p : headBits x n <+: s := ⟨u,hu.symm⟩
  have sub : cone s ⊆ PiNat.cylinder x n ∩ opens D := by
    intro y hy
    refine ⟨PiNat.mem_cylinder_iff.mpr ?_,s,hs,hy⟩
    intro i hi
    have hj : i < (headBits x n).length := by simpa [headBits] using hi
    simpa [headBits] using (hy i (lt_of_lt_of_le hj p.length_le)).trans (p.getElem hj).symm
  intro h0
  have no := measure_mono_null sub h0
  rw [weight] at no
  exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by finiteness : (2:ℝ≥0∞) ≠ ∞)) no

theorem selection (h : Ground V) (hd : rosterCode D ∈ V) :
    Laws.Matrix V (fun _ j => enumerate j ∈ D) := by
  let P (O G T e : ZFSet.{0}) := ∃ a ∈ O, ∃ b ∈ O, e = pair a b ∧
    ∃ w ∈ T, pair b w ∈ G
  apply Laws.matrix h (Q := fun s => P (s 1).val (s 2).val (s 3).val (s 0).val)
    (push ⟨_,h.infinity⟩ (push ⟨_,strings h⟩ (fun _ => ⟨_,hd⟩)))
  · unfold P
    first_order h
  intro i j
  change P ZFSet.omega (graph fun k => stringCode (enumerate k))
    (rosterCode D) (pair (nat i) (nat j)) ↔ _
  constructor
  · rintro ⟨a,_,b,_,e,w,hw,hw'⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain rfl := (mem_graph _ _ _).mp hw'
    exact (rosterMem _ _).mp hw
  · intro he
    exact ⟨_,nat_omega i,_,nat_omega j,rfl,_,(rosterMem _ _).mpr he,(mem_graph _ _ _).mpr rfl⟩

theorem openCode (h : Ground V) (hd : rosterCode D ∈ V) :
    ∃ c : Code, c.raw ∈ V ∧ c.denote = opens D := by
  have hC := Syntax.choices h (selection h hd) (cylinders h) (Syntax.constant h (emptyMem h))
  refine ⟨_,Syntax.entry h hC 0,?_⟩
  ext x
  rw [Syntax.choose,Code.denote,Set.mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    by_cases he : enumerate i ∈ D
    · exact ⟨_,he,by simpa only [ite_eq_left he,cone_eq] using hi⟩
    · simp [he,Code.denote_empty] at hi
  · rintro ⟨s,hs,hx⟩
    obtain ⟨i,rfl⟩ := onto s
    exact ⟨i,by simpa only [ite_eq_left hs,cone_eq] using hx⟩

theorem coneCode (h : Ground V) (s : String₂) : (cylinderCode s).raw ∈ V := by
  obtain ⟨i,rfl⟩ := onto s
  exact Syntax.entry h (cylinders h) i

end IU1084.Final
end

/- RefineRoster -/
noncomputable section
namespace IU1084.Final
open IUActualGroundForcing IU1082 ZFSet IU16410
open MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar fairHaar_translate)
open Laws
open scoped Classical ENNReal Topology
variable {V N : ZFSet.{0}} {d r z : Cantor}
open InvariantsUniversality.InvariantChoice.FiniteSlices
open Conditional (even odd read_odd)
open IU1083 (cylinderCode)
variable {D : Set String₂}

theorem oddCoded (h : Ground V) : Coded V odd :=
  (Bridge.symmetry h).recursive _ (ActualTotalRecursiveIn.succ.comp
    (ActualTotalRecursiveIn.mulConst 2))

def bits (i : ℕ) : Code :=
  (((even i).meet (odd i).neg).neg.meet ((even i).neg.meet (odd i)).neg).neg

theorem bitsCoded (h : Ground V) : Coded V bits := by
  have he : Coded V even := h.double
  have ho := oddCoded h
  exact Syntax.negs h (Syntax.meets h
    (Syntax.negs h (Syntax.meets h he (Syntax.negs h ho)))
    (Syntax.negs h (Syntax.meets h (Syntax.negs h he) ho)))

theorem bitsRead (x y : Cantor) : evaluate bits (weave x y) = mixBits x y := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [evaluate,decide_eq_true_eq,bits,Code.denote,Set.mem_compl_iff,Code.denote_meet,
    Set.mem_inter_iff,even,odd,Set.mem_ofPred_eq,weave_even,weave_odd,mixBits]
  cases x i <;> cases y i <;> decide

theorem paired (h : Ground V) (S : RandomModel V) (c u : Code) (hc : c.raw ∈ V)
    (hu : u.raw ∈ V) : ∃ a : Code, a.raw ∈ V ∧
      ∀ y, Heights.slice a y = c.denote ∩ mixBits y ⁻¹' u.denote := by
  obtain ⟨b,hb,t⟩ := pull_codes Bridge.tables Bridge.symmetry h _ (oddCoded h) c hc
  obtain ⟨w,hw,f⟩ := pull_codes Bridge.tables Bridge.symmetry h _ (bitsCoded h) u hu
  refine ⟨_,S.meet_mem hb hw,fun y => ?_⟩
  ext z
  change weave y z ∈ (b.meet w).denote ↔ _
  rw [Code.denote_meet,t,f]
  simp only [Set.mem_inter_iff,Set.mem_preimage,read_odd,bitsRead]

theorem positiveSection (h : Ground V) (S : RandomModel V) (hd : d ∈ R V)
    (hD : rosterCode D ∈ V) (hdo : denseOpen D) (q : S.P.Conditions) :
    fairHaar ((S.rep q).denote ∩ mixBits d ⁻¹' opens D) ≠ 0 := by
  obtain ⟨u,hu,eu⟩ := openCode h hD
  obtain ⟨a,ha,ea⟩ := paired h S _ _ (S.ground q) hu
  obtain ⟨b,hb,t⟩ := zeroReader h S ha
  simp only [ea,eu] at t
  have n0 := bad_null b.measurable (S.rep q).measurable (eu ▸ u.measurable)
    (S.pos q) (dense_mass hdo) (fun y => (t y).mp)
  exact fun eq => hd b hb n0 ((t d).mpr eq)

def translated (d : Cantor) (s : String₂) : String₂ :=
  List.ofFn fun i : Fin s.length => Bool.xor (d i.val) (s.get i)

theorem coneTranslate (d : Cantor) (s : String₂) :
    cone (translated d s) = mixBits d ⁻¹' cone s := by
  ext x
  simp only [Set.mem_preimage,cone,Set.mem_ofPred_eq,translated,List.length_ofFn,
    List.getElem_ofFn,List.get_eq_getElem,mixBits]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  change x i = Bool.xor (d i) s[i] ↔ Bool.xor (d i) (x i) = s[i]
  cases x i <;> cases d i <;> cases s[i] <;> decide

theorem chooseCone {Q : Set Cantor} (hp : fairHaar (Q ∩ mixBits d ⁻¹' opens D) ≠ 0) :
    ∃ s ∈ D, fairHaar (Q ∩ cone (translated d s)) ≠ 0 := by
  by_contra! hn
  have k : fairHaar (⋃ s : D, Q ∩ cone (translated d s.val)) = 0 :=
    measure_iUnion_null fun s => hn s.val s.property
  apply hp
  apply measure_mono_null _ k
  rintro x ⟨hx,s,hs,t⟩
  exact Set.mem_iUnion.mpr ⟨⟨s,hs⟩,hx,by rw [coneTranslate]; exact t⟩

/-- Only the selected finite translated word is used in the ground code.
No parameter naming d is needed in V. -/
theorem refineRoster (h : Ground V) (S : RandomModel V) (hd : d ∈ R V)
    (hD : rosterCode D ∈ V) (hdo : denseOpen D) (q : S.P.Conditions) :
    ∃ p : S.P.Conditions, S.P.le p q ∧ ∀ r ∈ (S.rep p).denote, mixBits d r ∈ opens D := by
  obtain ⟨s,hs,ht⟩ := chooseCone (positiveSection h S hd hD hdo q)
  have hpos : fairHaar ((S.rep q).meet (cylinderCode (translated d s))).denote ≠ 0 := by
    rwa [Code.denote_meet,Bridge.Words.cone_eq]
  obtain ⟨p,hp⟩ := S.all _ (S.meet_mem (S.ground q) (coneCode h _)) hpos
  refine ⟨p,S.refine_le _ _ ?_,?_⟩
  · rw [hp,Code.denote_meet]
    exact Set.inter_subset_left
  rw [hp,Code.denote_meet,Bridge.Words.cone_eq,coneTranslate]
  exact fun _ hr => ⟨s,hs,hr.2⟩

end IU1084.Final
end

/- Decisions -/
noncomputable section
namespace IU1084.Final
open IUActualGroundForcing IU1082 ZFSet IU16410
open MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar fairHaar_translate)
open Laws
open scoped Classical ENNReal Topology
variable {V N : ZFSet.{0}} {d r z : Cantor}

variable (S : RandomModel V)

/-- Modulo-null containment uses the same representatives as the old order. -/
def Below (p : S.P.Conditions) (a : Code) :=
  fairHaar ((S.rep p).denote \ a.denote) = 0

theorem below_of_subset {p : S.P.Conditions} {a : Code}
    (hs : (S.rep p).denote ⊆ a.denote) : Below S p a := by
  rw [Below,Set.sdiff_eq_empty.mpr hs,measure_empty]

theorem takePart (q : S.P.Conditions) {a : Code} (ha : a.raw ∈ V)
    (hp : fairHaar ((S.rep q).denote ∩ a.denote) ≠ 0) :
    ∃ p, S.P.le p q ∧ Below S p a := by
  obtain ⟨p,e⟩ := S.all _ (S.meet_mem (S.ground q) ha) (by rwa [Code.denote_meet])
  refine ⟨p,S.refine_le _ _ ?_,below_of_subset S ?_⟩
  · rw [e,Code.denote_meet]
    exact Set.inter_subset_left
  · rw [e,Code.denote_meet]
    exact Set.inter_subset_right

theorem decidePart (q : S.P.Conditions) {a : Code} (ha : a.raw ∈ V) :
    ∃ p, S.P.le p q ∧ (Below S p a ∨ Below S p a.neg) := by
  by_cases hp : fairHaar ((S.rep q).denote ∩ a.denote) = 0
  · refine ⟨q,S.P.refl q,.inr ?_⟩
    rw [Below,Code.denote,Set.sdiff_compl]
    exact hp
  obtain ⟨p,hp,h⟩ := takePart S q ha hp
  exact ⟨p,hp,.inl h⟩

theorem decideJoin (q : S.P.Conditions) {f : ℕ → Code} (hf : (Code.join f).raw ∈ V) :
    ∃ p, S.P.le p q ∧ ((∃ i, Below S p (f i)) ∨ Below S p (Code.join f).neg) := by
  by_cases hp : ∃ i, fairHaar ((S.rep q).denote ∩ (f i).denote) ≠ 0
  · obtain ⟨i,hi⟩ := hp
    have ci : (f i).raw ∈ V := S.graph_mem (f := fun j => (f j).raw)
      (S.second (a := nat 1) hf) i
    obtain ⟨p,hp,h⟩ := takePart S q ci hi
    exact ⟨p,hp,.inl ⟨i,h⟩⟩
  push Not at hp
  refine ⟨q,S.P.refl q,.inr ?_⟩
  rw [Below,Code.denote,Set.sdiff_compl,Code.denote,Set.inter_iUnion]
  exact measure_iUnion_null hp

def query (a : Code) (p : S.P.Conditions) : Prop :=
  match a with
  | .bit i => Below S p (.bit i) ∨ Below S p (.neg (.bit i))
  | .neg c => Below S p c ∨ Below S p c.neg
  | .join f => (∃ i, Below S p (f i)) ∨ Below S p (Code.join f).neg

theorem query_dense (a : Code) (ha : a.raw ∈ V) (q : S.P.Conditions) :
    ∃ p, S.P.le p q ∧ query S a p := by
  cases a with
  | bit i => exact decidePart S q ha
  | neg c => exact decidePart S q (a := c) (S.second (a := nat 0) ha)
  | join f => exact decideJoin S q ha

/-- A decreasing sequence satisfying the ground syntax queries. -/
structure Run where
  seq : ℕ → S.P.Conditions
  down : ∀ {i j}, i ≤ j → S.P.le (seq j) (seq i)
  asks : ∀ a : Code, a.raw ∈ V → ∃ n, query S a (seq n)

namespace Run
variable {S} (H : Run S)

def Hit (a : Code) := ∃ n, Below S (H.seq n) a

def point : Cantor := fun i => decide (H.Hit (.bit i))

theorem witness (n : ℕ) : ∃ x ∈ R V, H.seq n ∈ S.G x := by
  obtain ⟨x,hx,hr⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (S.pos (H.seq n))
    (ae_restrict_of_ae (R_ae V S.count))
  exact ⟨x,hr,hx⟩

theorem consistent {a : Code} (ha : a.raw ∈ V) (hit : H.Hit a) : ¬ H.Hit a.neg := by
  obtain ⟨i,hi⟩ := hit
  rintro ⟨j,hj⟩
  obtain ⟨x,hx,hm⟩ := H.witness (max i j)
  have p := S.upwards hx hm (H.down (le_max_left i j))
  have q := S.upwards hx hm (H.down (le_max_right i j))
  exact (S.dominates (S.neg_mem ha) hj hx q) (S.dominates ha hi hx p)

theorem hitNeg {a : Code} (ha : a.raw ∈ V) : H.Hit a.neg ↔ ¬ H.Hit a := by
  refine ⟨fun n p => H.consistent ha p n,fun h => ?_⟩
  obtain ⟨i,t⟩ := H.asks a.neg (S.neg_mem ha)
  exact ⟨i,t.resolve_left (fun k => h ⟨i,k⟩)⟩

theorem hitJoin {f : ℕ → Code} (hf : (Code.join f).raw ∈ V) :
    H.Hit (Code.join f) ↔ ∃ i, H.Hit (f i) := by
  constructor
  · intro hit
    obtain ⟨n,t⟩ := H.asks _ hf
    rcases t with ⟨i,hi⟩|no
    · exact ⟨i,n,hi⟩
    · exact (H.consistent hf hit ⟨n,no⟩).elim
  · rintro ⟨i,n,hn⟩
    refine ⟨n,?_⟩
    rw [Below,Code.denote]
    exact measure_mono_null (Set.sdiff_subset_sdiff_right (Set.subset_iUnion (fun i => (f i).denote) i)) hn

theorem truth (a : Code) (ha : a.raw ∈ V) : H.Hit a ↔ H.point ∈ a.denote := by
  induction a with
  | bit i => simp [point,Code.denote]
  | neg a ih =>
    have hc : a.raw ∈ V := S.second (a := nat 0) ha
    rw [H.hitNeg hc,ih hc,Code.denote,Set.mem_compl_iff]
  | join f ih =>
    rw [H.hitJoin ha,Code.denote,Set.mem_iUnion]
    exact exists_congr fun i => ih i (S.graph_mem (f := fun j => (f j).raw)
      (S.second (a := nat 1) ha) i)

theorem random : H.point ∈ R V := by
  intro a ha h0 hm
  obtain ⟨n,h⟩ := (H.truth a ha).mpr hm
  obtain ⟨x,hx,hp⟩ := H.witness n
  exact hx _ ha h0 (S.dominates ha h hx hp)

theorem filter_eq : S.G H.point = {q | ∃ n, S.P.le (H.seq n) q} := by
  ext q
  change H.point ∈ (S.rep q).denote ↔ ∃ n, S.P.le (H.seq n) q
  rw [← H.truth _ (S.ground q)]
  exact exists_congr fun n => (S.order _ _).symm

theorem member (n : ℕ) : H.seq n ∈ S.G H.point := by
  rw [H.filter_eq]
  exact ⟨n,S.P.refl _⟩

end Run
end IU1084.Final
end

/- GroundGeneric -/
noncomputable section
namespace IU1084.Final
open IUActualGroundForcing IU1082 ZFSet IU16410
open MeasureTheory Filter
open InvariantsUniversality.JPCube (Cantor fairHaar fairHaar_translate)
open Laws
open scoped Classical ENNReal Topology
variable {V N : ZFSet.{0}} {d r z : Cantor}

variable (S : RandomModel V)

/-- Simultaneous external countable requirements, all on the old carrier. -/
theorem descend {I : Type*} [Countable I] [Nonempty I] (seed : S.P.Conditions)
    (T : I → S.P.Conditions → Prop)
    (ht : ∀ i q, ∃ p, S.P.le p q ∧ T i p) :
    ∃ seq : ℕ → S.P.Conditions, (∀ {i j}, i ≤ j → S.P.le (seq j) (seq i)) ∧
      ∀ i, ∃ n, T i (seq n) := by
  obtain ⟨f,hf⟩ := exists_surjective_nat I
  choose next step using ht
  let seq : ℕ → S.P.Conditions := Nat.rec seed (fun n q => next (f n) q)
  refine ⟨seq,?_,?_⟩
  · intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact S.P.refl (seq i)
    | succ j _ ih =>
      exact S.P.trans (p := seq (j+1)) (q := seq j) (r := seq i)
        (step (f j) (seq j)).1 ih
  · intro i
    obtain ⟨n,rfl⟩ := hf i
    exact ⟨n+1,(step (f n) (seq n)).2⟩

abbrev Raw (V : ZFSet.{0}) := {a : Code // a.raw ∈ V}
abbrev Roster (V : ZFSet.{0}) := {D : Set String₂ // rosterCode D ∈ V ∧ denseOpen D}
abbrev DenseOld (N : ZFSet.{0}) :=
  {D : ZFSet.{0} // D ∈ N ∧ D ⊆ S.P.carrier ∧
    ∀ q : S.P.Conditions, ∃ p : S.P.Conditions, S.P.le p q ∧ p.val ∈ D}

include S in
theorem rawCount : Countable (Raw V) := by
  let := S.count
  exact Function.Injective.countable (f := fun a : Raw V => (⟨a.val.raw,a.property⟩ : ↥V))
    fun _ _ e => Subtype.ext (Code.raw_injective (congrArg Subtype.val e))

include S in
theorem rosterCount : Countable (Roster V) := by
  let := S.count
  exact Function.Injective.countable
    (f := fun D : Roster V => (⟨rosterCode D.val,D.property.1⟩ : ↥V))
    fun _ _ e => Subtype.ext (rosterInj (congrArg Subtype.val e))

theorem denseCount (hn : Ground N) : Countable (DenseOld S N) := by
  let := hn.count
  exact Function.Injective.countable
    (f := fun D : DenseOld S N => (⟨D.val,D.property.1⟩ : ↥N))
    fun _ _ e => Subtype.ext (congrArg (fun x : ↥N => x.val) e)

def task (d : Cantor) (N : ZFSet.{0}) :
    Raw V ⊕ Roster V ⊕ DenseOld S N → S.P.Conditions → Prop
  | .inl c => query S c.val
  | .inr (.inl D) => fun p => ∀ r ∈ (S.rep p).denote, mixBits d r ∈ opens D.val
  | .inr (.inr D) => fun p => p.val ∈ D.val

theorem tasks_dense (h : Ground V) (hd : d ∈ R V) (N : ZFSet.{0})
    (i : Raw V ⊕ Roster V ⊕ DenseOld S N) (q : S.P.Conditions) :
    ∃ p, S.P.le p q ∧ task S d N i p := by
  rcases i with c|D|D
  · exact query_dense S c.val c.property q
  · exact refineRoster h S hd D.property.1 D.property.2 q
  · exact D.property.2.2 q

theorem allTasks (h : Ground V) (hd : d ∈ R V) (hn : Ground N) :
    ∃ H : Run S, CohenOver V (mixBits d H.point) ∧
      ∀ D : DenseOld S N, ∃ p ∈ S.G H.point, p.val ∈ D.val := by
  let := rawCount S
  let := rosterCount S
  let := denseCount S hn
  let : Nonempty (Raw V) := ⟨⟨Code.bit 0,h.num 0⟩⟩
  obtain ⟨seed,_⟩ := (S.generic hd).nonempty
  obtain ⟨f,hf,t⟩ := descend S seed (task S d N) (tasks_dense S h hd N)
  let H : Run S := ⟨f,hf,fun a ha => t (.inl ⟨a,ha⟩)⟩
  refine ⟨H,?_,?_⟩
  · intro D hD ho
    obtain ⟨n,tn⟩ := t (.inr (.inl ⟨D,hD,ho⟩))
    exact meets_of_mem (tn H.point (H.member n))
  · intro D
    obtain ⟨n,tn⟩ := t (.inr (.inr D))
    exact ⟨_,H.member n,tn⟩

theorem oldProduct : OldProduct := by
  intro V h S d hd
  have hn := h.extension Bridge.randomPreservation S hd
  obtain ⟨H,hc,t⟩ := allTasks S h hd hn
  have g := S.generic H.random
  exact ⟨H.point,H.random,⟨g.nonempty,g.directed,g.upward,
    fun hD hs he => t ⟨_,hD,hs,he⟩⟩,hc⟩

/-- Theorem 10.8.4, reverse inclusion over one random ground. -/
theorem reverse_inclusion_over_one_random_ground
    {M A B : ZFSet.{0}} (hM : Ground M) (hA : Bridge.One hM A) (hB : Bridge.One hM B) :
    let S := Bridge.stage hA.ground
    let T := Bridge.stage hB.ground
    let W := ∃ f : IU1082.R A → IU1082.R B, IU1082.Weak S T f
    let D := ∃ f : IU1082.R A → IU1082.R B,
      Measurable f ∧ ∀ x y, S.E x.val y.val ↔ T.E (f x).val (f y).val
    (W ↔ D) ∧ (D ↔ B ⊆ A) :=
  Bridge.reverse_inclusion_with_protected_inputs updated oldProduct hM hA hB

end IU1084.Final
end
