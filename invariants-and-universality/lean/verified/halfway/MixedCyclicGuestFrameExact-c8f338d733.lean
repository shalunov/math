module
public import MixedCyclicAxesExact
public import LabeledFreeFamilyExact
public import LabeledTorsionReadbackExact
public import JointGroupsCyclicReindexExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical Coordinates LevelDivision.Code LevelDivision BigOperators Cardinal
open Function Set MeasureTheory Cardinal Coordinates SuccessiveRoots KunenBorel LevelDivision LevelDivision.Code
open IU.Root.Ch17.JointGroups
noncomputable section

def labelledAxis {I : Type} (b : Bool) (tag : I → AxisTag b)
    (e : I ↪ Cantor) : I ↪ AxisLabels b :=
  ⟨fun i => axisLabelPack b (tag i,e i),fun i j h => by
    apply e.injective
    simpa only [axisLabelRead_pack] using congrArg (fun x => (axisLabelRead b x).2) h⟩

theorem labelledAxis_order {I : Type} (b : Bool) (tag : I → AxisTag b) (e : I ↪ Cantor) (i : I) :
    axisLabelOrder b (labelledAxis b tag e i) = axisTagOrder b (tag i) := by
  rw [← axisLabelOrder_read b,show axisLabelRead b (labelledAxis b tag e i) = (tag i,e i) from
    axisLabelRead_pack b (tag i,e i)]

def labelledCyclic {I : Type} (b : Bool) (tag : I → AxisTag b) (e : I ↪ Cantor) :
    CyclicSum (fun i => axisTagOrder b (tag i)) →+ CyclicSum (axisLabelOrder b) :=
  cyclicReindex (labelledAxis b tag e) (fun i => (labelledAxis_order b tag e i).symm)

theorem labelledCyclic_generator {I : Type} (b : Bool) (tag : I → AxisTag b) (e : I ↪ Cantor) (i : I) :
    labelledCyclic b tag e (cyclicGenerator (fun i => axisTagOrder b (tag i)) i) =
      cyclicGenerator (axisLabelOrder b) (labelledAxis b tag e i) := by
  unfold labelledCyclic cyclicGenerator
  exact cyclicReindex_one _ _ _

theorem labelledCyclic_pack {I : Type} (b : Bool) (tag : I → AxisTag b) (e : I ↪ Cantor)
    (x : I →₀ ℤ) :
    labelledCyclic b tag e (cyclicPack (fun i => axisTagOrder b (tag i)) x) =
      cyclicPack (axisLabelOrder b) (Finsupp.mapDomain (labelledAxis b tag e) x) := by
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero,Finsupp.mapDomain_zero,map_zero]
  | add a b' ha hb => rw [map_add,map_add,Finsupp.mapDomain_add,map_add,ha,hb]
  | single i a =>
    simp only [cyclicPack,assemble_single,Finsupp.mapDomain_single,map_zsmul,labelledCyclic_generator]

structure CyclicGuestFrame (b : Bool) (A : Type) [AddCommGroup A] (k : Cardinal.{0}) where
  index : Type
  small : #index ≤ k
  tag : index → AxisTag b
  source : CyclicSum (fun i => axisTagOrder b (tag i)) →+ A
  toHost : (index ↪ Cantor) → A →+ AxisHost b
  order : A → ℕ
  order_pos : ∀ x, 0 < order x
  order_kills : ∀ x, b=true → order x • x = 0
  rep : ∀ (e : index ↪ Cantor) (m : ℕ), 0 < m → ∀ x : A,
      order x ∣ m → (actualAxisRecords b).order (toHost e x) ∣ m →
      ∃ w : CyclicSum (fun i => axisTagOrder b (tag i)),
        (b=true → m • w = 0) ∧
        (∃ d, source w - x = m • d) ∧
        ∃ d, (actualAxisRecords b).trunc m (toHost e x) - labelledCyclic b tag e w = m • d

theorem flatBasicIndex_small {A : Type} [AddCommGroup A] {k : Cardinal.{0}}
    (hk : ℵ₀ ≤ k) (hA : #A ≤ k) : #(FlatBasicIndex A) ≤ k := by
  let e (p : PrimeNat) := basicTaskLabel (A:=A) (X:=A) le_rfl p
  have he : Injective (fun i : FlatBasicIndex A => (i.1,e i.1 i.2)) := by
    rintro ⟨p,i⟩ ⟨q,j⟩ h
    have eq : p=q := congrArg Prod.fst h
    subst q
    have eq' : i=j := (e p).injective (congrArg Prod.snd h)
    rw [eq']
  exact (Cardinal.mk_le_of_injective he).trans (by
    rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    exact (mul_le_mul' (Cardinal.mk_le_aleph0.trans hk) hA).trans_eq (Cardinal.mul_eq_self hk))

def guestFrame_free {A : Type} [AddCommGroup A] {k : Cardinal.{0}} (hk : ℵ₀ ≤ k)
    (hA : #A ≤ k) (hQ : TorsionFreeByPositive A) : CyclicGuestFrame false A k := by
  let b := (labeled_free_basis_exists hk hA).choose
  let I := Σ p, b.index p
  let tag : I → AxisTag false := fun _ => PUnit.unit
  let L (i : I) := b.lift i.1 i.2
  let src := cyclicAssemble L (n:=fun i => axisTagOrder false (tag i)) (fun _ => zero_nsmul _)
  let toH (e : I ↪ Cantor) := homToR hQ (primeFamilyRelabel b (labelledAxis false tag e))
  refine ⟨I,(labeled_free_basis_exists hk hA).choose_spec,tag,src,toH,fun _ => 1,
    fun _ => Nat.one_pos,(fun _ h => (Bool.false_ne_true h).elim),?_⟩
  intro e m hm x _ _
  obtain ⟨w,hw,hwq⟩ := labeled_free_family_lift hQ b (labelledAxis false tag e) m hm x
  refine ⟨cyclicPack _ w,(fun h => (Bool.false_ne_true h).elim),?_,0,?_⟩
  · change ∃ d, cyclicAssemble _ _ (cyclicPack _ w) - x = m • d
    rw [cyclicAssemble_pack]
    obtain ⟨d,hd⟩ := quotientMod_eq_iff.mp hwq
    exact ⟨d,hd.symm⟩
  · rw [labelledCyclic_pack,hw]
    change cyclicPack (fun _ : CantorLex => 0)
      (pack ((freeAxisRecords cantorLex_measurable_lt).record m (toH e x))) -
      cyclicPack (fun _ : CantorLex => 0) (freeTruncation m hm (toH e x)) = m • 0
    simp only [freeAxisRecords,dite_eq_left hm,pack_canonicalCode,sub_self,nsmul_zero]

def guestFrame_torsion {A : Type} [AddCommGroup A] {k : Cardinal.{0}} (hk : ℵ₀ ≤ k)
    (hA : #A ≤ k) (hT : IsTorsionPositive A) : CyclicGuestFrame true A k := by
  let I := FlatBasicIndex A
  let tag (i : I) : AxisTag true := (i.1,⟨(primaryData A i.1).degree i.2,(primaryData A i.1).pos i.2⟩)
  let src := (basicMap A).comp (flatBasicEquiv A).symm.toAddMonoidHom
  let cyc (e : I ↪ Cantor) : BasicSum A →+ B CantorLex :=
    (labelledCyclic true tag e).comp (flatBasicEquiv A).toAddMonoidHom
  let toH (e : I ↪ Cantor) := torsionLabels hT (cyc e)
  refine ⟨I,flatBasicIndex_small hk hA,tag,src,toH,leastPositiveAnnihilator hT,
    fun x => (leastPositiveAnnihilator_spec hT x).1,fun x _ => (leastPositiveAnnihilator_spec hT x).2,?_⟩
  intro e m hm x hmx _
  have hmKill : m • x=0 := by
    obtain ⟨z,hz⟩ := hmx
    rw [hz,mul_comm,mul_smul,(leastPositiveAnnihilator_spec hT x).2,nsmul_zero]
  obtain ⟨v,hv,_,hvq,d,hd⟩ := labeled_torsion_clipped_joint_rep hT BOrder BOrder_pos (cyc e) hm x hmKill
  refine ⟨flatBasicEquiv A v,fun _ => ?_,?_,d,?_⟩
  · change m • flatBasicEquiv A v = 0
    have hh := map_nsmul (flatBasicEquiv A).toAddMonoidHom m v
    rw [hv,map_zero] at hh
    exact hh.symm
  · change ∃ d, basicMap A ((flatBasicEquiv A).symm (flatBasicEquiv A v)) - x = m • d
    rw [AddEquiv.symm_apply_apply]
    obtain ⟨z,hz⟩ := quotientMod_eq_iff.mp hvq
    exact ⟨z,hz.symm⟩
  · change (torsionAxisRecords bIndex_measurable_lt BOrder BOrder_pos BOrder_measurable).trunc m
      (toH e x) - cyc e v = m • d
    change cyclicPack BOrder (pack ((torsionAxisRecords bIndex_measurable_lt BOrder BOrder_pos
      BOrder_measurable).record m (toH e x))) - cyc e v = m • d
    simpa only [torsionAxisRecords,dite_eq_left hm,pack_canonicalCode,cyclicPack_integerWord] using hd

end
end InvariantsUniversality.BorelTensors
#print axioms InvariantsUniversality.BorelTensors.guestFrame_free
#print axioms InvariantsUniversality.BorelTensors.guestFrame_torsion
