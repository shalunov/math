import IUHeadlineFiberCanonizationClosedStock

section
namespace InvariantsUniversality.Chapter4.BorelIndependence
open Set Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [PolishSpace X] [BorelSpace X]

def neighbors (R : X→X→Prop) (A : Set X) : Set X :=
  Prod.fst '' ({p : X×X | R p.1 p.2}∩Prod.snd ⁻¹' A)

theorem analytic_inter {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {A B : Set Y} (hA : AnalyticSet A) (hB : AnalyticSet B) : AnalyticSet (A∩B) := by
  let C := fun b : Bool => if b then A else B
  have hC (b : Bool) : AnalyticSet (C b) := by cases b <;> simpa [C] using (by first | exact hA | exact hB)
  have h := AnalyticSet.iInter hC
  rw [show (⋂ b,C b)=A∩B by ext y; simp [Bool.forall_bool,C,and_comm]] at h
  exact h

theorem analytic_neighbors (R : X→X→Prop) (hR : AnalyticSet {p : X×X | R p.1 p.2})
    {A : Set X} (hA : AnalyticSet A) : AnalyticSet (neighbors R A) :=
  (analytic_inter hR (hA.preimage continuous_snd)).image_of_continuous continuous_fst

theorem mem_neighbors {R : X→X→Prop} {A : Set X} {x : X} :
    x∈neighbors R A ↔ ∃ y∈A,R x y := by
  constructor
  · rintro ⟨⟨x,y⟩,⟨hr,hy⟩,rfl⟩
    exact ⟨y,hy,hr⟩
  · rintro ⟨y,hy,hr⟩
    exact ⟨(x,y),⟨hr,hy⟩,rfl⟩

/-- Exact Borel enlargement of an analytic independent set for an analytic symmetric graph. -/
theorem analytic_independent_borel_extension
    (R : X→X→Prop) (hR : AnalyticSet {p : X×X | R p.1 p.2})
    (hs : ∀ ⦃x y⦄,R x y → R y x) (A : Set X) (hA : AnalyticSet A)
    (hI : ∀ x∈A,∀ y∈A,¬R x y) :
    ∃ B : Set X,MeasurableSet B ∧ A⊆B ∧ ∀ x∈B,∀ y∈B,¬R x y := by
  have hN : AnalyticSet (neighbors R A) := analytic_neighbors R hR hA
  have hD : Disjoint A (neighbors R A) := disjoint_left.mpr fun x hx hn => by
    obtain ⟨y,hy,hr⟩ := mem_neighbors.mp hn
    exact hI x hx y hy hr
  obtain ⟨B,hAB,hBN,mB⟩ := hA.measurablySeparable hN hD
  have hN' : AnalyticSet (neighbors R B) := analytic_neighbors R hR mB.analyticSet
  have hD' : Disjoint A (neighbors R B) := disjoint_left.mpr fun x hx hn => by
    obtain ⟨y,hy,hr⟩ := mem_neighbors.mp hn
    exact disjoint_left.mp hBN (mem_neighbors.mpr ⟨x,hx,hs hr⟩) hy
  obtain ⟨C,hAC,hCN,mC⟩ := hA.measurablySeparable hN' hD'
  refine ⟨B∩C,mB.inter mC,fun x hx => ⟨hAB hx,hAC hx⟩,?_⟩
  exact fun x hx y hy hr => disjoint_left.mp hCN (mem_neighbors.mpr ⟨y,hy.1,hr⟩) hx.2

#print axioms analytic_independent_borel_extension
end InvariantsUniversality.Chapter4.BorelIndependence
end

section
universe u z

namespace InvariantsUniversality.Chapter4.FiberTests
open Set MeasureTheory Topology Ordinal Function Order
open Chapter4.Interval
noncomputable section

/-- Every strictly lower Borel target forces a full source fiber. -/
def BorelRegular (A : Code) : Prop :=
  ∀ (Y : Type z) [MeasurableSpace Y] [StandardBorelSpace Y]
    (R : Chapter1.Relation Y), Equivalence R → MeasurableSet {p : Y×Y | R p.1 p.2} →
    Chapter1.Reduces R A.rel → ¬ Chapter1.Reduces A.rel R → AllHomomorphismsForce A.rel R A.rel

/-- Every Borel target to which the source does not reduce forces a full fiber. -/
def BorelPrime (A : Code) : Prop :=
  ∀ (Y : Type z) [MeasurableSpace Y] [StandardBorelSpace Y]
    (R : Chapter1.Relation Y), Equivalence R → MeasurableSet {p : Y×Y | R p.1 p.2} →
    ¬ Chapter1.Reduces A.rel R → AllHomomorphismsForce A.rel R A.rel

/-- Full fiber or a Borel full-degree subspace where the coarsening agrees. -/
def UniformlyBorelPrime (A : Code) : Prop :=
  ∀ R : Chapter1.Relation A.carrier, Equivalence R →
    MeasurableSet {p : A.carrier×A.carrier | R p.1 p.2} → (∀ x y,A.rel x y → R x y) →
    (∃ x,Chapter1.Reduces A.rel (Chapter1.restrictRel A.rel (Chapter1.pointClass R x))) ∨
    ∃ B : Set A.carrier,MeasurableSet B ∧ Chapter1.Reduces A.rel (Chapter1.restrictRel A.rel B) ∧
      ∀ x∈B,∀ y∈B,R x y ↔ A.rel x y

theorem UniformlyBorelPrime.prime {A : Code} (h : UniformlyBorelPrime A) : BorelPrime.{z} A := by
  intro Y iY sY R he hR hn f hf
  let K := Kernel R f
  have mK : MeasurableSet {p : A.carrier×A.carrier | K p.1 p.2} :=
    hR.preimage (hf.1.prodMap hf.1)
  have eK : Equivalence K :=
    ⟨fun x => he.refl (f x),fun h' => he.symm h',fun h' h'' => he.trans h' h''⟩
  rcases h K eK mK hf.2 with good | ⟨B,_,hB,hReflect⟩
  · exact good
  · exfalso
    apply hn
    obtain ⟨g,mg,hg⟩ := hB
    refine ⟨fun x => f (g x).val,hf.1.comp (measurable_subtype_coe.comp mg),fun x y => ?_⟩
    exact (hg x y).trans ((hReflect _ (g x).prop _ (g y).prop).symm)

theorem BorelPrime.regular {A : Code} (h : BorelPrime.{z} A) : BorelRegular.{z} A := by
  intro Y mY sY R hE hR _ hn
  exact h Y R hE hR hn

theorem fs_primeTo_iff_leading_power {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a)
    (hc : Countable (Iio a)) (ha : 0<a) (hCan : ActualAnalyticCanonization M Unit)
    {Y : Type z} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (R : Chapter1.Relation Y) (hEqR : Equivalence R) (hR : AnalyticBorelGraph R) :
    AllHomomorphismsForce (FS M.L a).rel R (FS M.L a).rel ↔
      ¬ Chapter1.Reduces (FS M.L (ω^Ordinal.log ω a)).rel R := by
  let A := FS M.L a
  let _ : StandardBorelSpace A.carrier := fsStandard M.L a
  let _ : Nonempty A.carrier := ⟨A.point⟩
  let := upgradeStandardBorel A.carrier
  let := upgradeStandardBorel Y
  have hI : Chapter1.Reduces A.rel A.rel := ⟨id,measurable_id,fun _ _ => Iff.rfl⟩
  exact prime_to_iff_leading_power_of_canonization_and_strictness hc ha M A.rel R hEqR hR
    hCan (fsStrictBelow_of_countable hc M.L) hI hI

theorem fs_analytic_constant_or_reduction {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a)
    (hc : Countable (Iio a)) (ha : 0<a) (hCan : ActualAnalyticCanonization M Unit)
    (hp : Ordinal.IsPrincipal (· + ·) a)
    {Y : Type z} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (R : Chapter1.Relation Y) (hEqR : Equivalence R) (hR : AnalyticBorelGraph R)
    (f : (FS M.L a).carrier→Y) (hf : Homomorphism (FS M.L a).rel R f) :
    ∃ g : (FS M.L a).carrier→(FS M.L a).carrier, Measurable g ∧
      (∀ x y,(FS M.L a).rel x y ↔ (FS M.L a).rel (g x) (g y)) ∧
      ((∀ x y,R (f (g x)) (f (g y))) ∨
        (∀ x y,(FS M.L a).rel x y ↔ R (f (g x)) (f (g y)))) := by
  let A := FS M.L a
  let _ : StandardBorelSpace A.carrier := fsStandard M.L a
  let := upgradeStandardBorel A.carrier
  let := upgradeStandardBorel Y
  have hI : Chapter1.Reduces A.rel A.rel := ⟨id,measurable_id,fun _ _ => Iff.rfl⟩
  exact principal_analytic_constant_or_reduction_copy_of_canonization hc ha M A.rel R hEqR hR
    hp hCan ⟨hI,hI⟩ f hf

theorem fs_uniformly_prime_of_principal {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a)
    (hc : Countable (Iio a)) (ha : 0<a) (hCan : ActualAnalyticCanonization M Unit)
    (hp : Ordinal.IsPrincipal (· + ·) a) :
    UniformlyBorelPrime (FS M.L a) := by
  let A := FS M.L a
  let _ : StandardBorelSpace A.carrier := fsStandard M.L a
  let _ : Nonempty A.carrier := ⟨A.point⟩
  let := upgradeStandardBorel A.carrier
  intro R he hR hER
  have haR : AnalyticBorelGraph R := hR.analyticSet
  obtain ⟨g,mg,hg,h⟩ := fs_analytic_constant_or_reduction M hc ha hCan hp R he haR id
    ⟨measurable_id,hER⟩
  rcases h with hconst | hreduce
  · left
    let v (x : A.carrier) : Chapter1.pointClass R (g A.point) := ⟨g x,hconst A.point x⟩
    exact ⟨g A.point,v,mg.subtype_mk,hg⟩
  · right
    let F := fun x y => R x y ∧ ¬ A.rel x y
    have mF : MeasurableSet {p : A.carrier×A.carrier | F p.1 p.2} :=
      hR.inter (fsBorel M.L a).compl
    have symmF (x y : A.carrier) (h : F x y) : F y x :=
      ⟨he.symm h.1,fun h' => h.2 (A.equiv.symm h')⟩
    let S := range g
    have aS : AnalyticSet S := by
      change AnalyticSet (range g)
      rw [← image_univ]
      exact MeasurableSet.univ.analyticSet_image mg
    have indS : ∀ x∈S,∀ y∈S,¬F x y := by
      rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hF
      exact hF.2 ((hg x y).mp ((hreduce x y).mpr hF.1))
    obtain ⟨B,mB,sB,hB⟩ :=
      BorelIndependence.analytic_independent_borel_extension F mF.analyticSet symmF S aS indS
    let v (x : A.carrier) : B := ⟨g x,sB (mem_range_self x)⟩
    exact ⟨B,mB,⟨v,mg.subtype_mk,hg⟩,
      fun x hx y hy => ⟨fun h' => by
        by_contra hn
        exact hB x hx y hy ⟨h',hn⟩,hER x y⟩⟩

theorem measurable_analyticBorelGraph {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    {R : Chapter1.Relation Y} (h : MeasurableSet {p : Y×Y | R p.1 p.2}) :
    AnalyticBorelGraph R := by
  let := upgradeStandardBorel Y
  exact h.analyticSet

theorem fs_power_of_regular {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a)
    (hc : Countable (Iio a)) (ha : 0<a) (hCan : ActualAnalyticCanonization M Unit)
    (hReg : BorelRegular.{z} (FS M.L a)) :
    ∃ β : Ordinal.{u}, Countable (Iio β) ∧ a=ω^β := by
  let b := ω ^ Ordinal.log ω a
  have hb : b≤a := opow_log_le_self ω ha.ne'
  by_cases h : a=b
  · refine ⟨Ordinal.log ω a,countableOrdinalDown hc ?_,h⟩
    exact (right_le_opow _ one_lt_omega0).trans hb
  · have hba : b<a := lt_of_le_of_ne hb (Ne.symm h)
    let A := FS M.L a
    let C := FS M.L b
    let _ : StandardBorelSpace C.carrier := fsStandard M.L b
    let := upgradeStandardBorel C.carrier
    let Y := ULift.{z} C.carrier
    let _ : PolishSpace Y := (Homeomorph.ulift : Y ≃ₜ C.carrier).isClosedEmbedding.polishSpace
    let _ : StandardBorelSpace Y := inferInstance
    let _ : Nonempty Y := ⟨ULift.up C.point⟩
    let R (x y : Y) : Prop := C.rel x.down y.down
    let e : Y ≃ᵐ C.carrier := MeasurableEquiv.ulift
    have hE : Equivalence R := ⟨fun x => C.equiv.refl x.down,C.equiv.symm,C.equiv.trans⟩
    have mR : MeasurableSet {p : Y×Y | R p.1 p.2} :=
      (fsBorel M.L b).preimage (e.measurable.prodMap e.measurable)
    have aR : AnalyticBorelGraph R := measurable_analyticBorelGraph mR
    have hUp : Chapter1.Reduces C.rel R := ⟨e.symm,e.symm.measurable,fun _ _ => Iff.rfl⟩
    have hDown : Chapter1.Reduces R C.rel := ⟨e,e.measurable,fun _ _ => Iff.rfl⟩
    have hLow : Chapter1.Reduces C.rel A.rel := fsMono M.L a hc b hb
    have hNot : ¬Chapter1.Reduces A.rel R :=
      fun h' => VirtualBaire.fs_strict_of_lt M.L hc hba (h'.trans hDown)
    have forced := hReg Y R hE mR (hDown.trans hLow) hNot
    exact ((fs_primeTo_iff_leading_power M hc ha hCan R hE aR).mp forced hUp).elim

def IsCountableOmegaPower (a : Ordinal.{u}) : Prop :=
  ∃ β : Ordinal.{u}, Countable (Iio β) ∧ a=ω^β

/-- Exact 4.3.2 conclusions once the one-kernel case of 4.1.1 supplies its copy. -/
theorem printed_powers_of_omega_4_3_2_of_canonization {a : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Iio a)) (ha : 0<a)
    (hCan : ActualAnalyticCanonization M Unit) :
    (IsCountableOmegaPower a ↔ UniformlyBorelPrime (FS M.L a)) ∧
    (IsCountableOmegaPower a ↔ BorelPrime.{z} (FS M.L a)) ∧
    (IsCountableOmegaPower a ↔ BorelRegular.{z} (FS M.L a)) ∧
    (∀ (Y : Type z) [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
      (R : Chapter1.Relation Y), Equivalence R → AnalyticBorelGraph R →
      (AllHomomorphismsForce (FS M.L a).rel R (FS M.L a).rel ↔
        ¬ Chapter1.Reduces (FS M.L (ω^Ordinal.log ω a)).rel R)) ∧
    (IsCountableOmegaPower a → ∀ (Y : Type z) [MeasurableSpace Y]
      [StandardBorelSpace Y] [Nonempty Y] (R : Chapter1.Relation Y),
      Equivalence R → AnalyticBorelGraph R → ∀ f : (FS M.L a).carrier→Y,
      Homomorphism (FS M.L a).rel R f →
      ∃ g : (FS M.L a).carrier→(FS M.L a).carrier, Measurable g ∧
        (∀ x y,(FS M.L a).rel x y ↔ (FS M.L a).rel (g x) (g y)) ∧
        ((∀ x y,R (f (g x)) (f (g y))) ∨
          (∀ x y,(FS M.L a).rel x y ↔ R (f (g x)) (f (g y))))) := by
  have hP : IsCountableOmegaPower a → Ordinal.IsPrincipal (· + ·) a :=
    fun ⟨β,_,hβ⟩ => hβ.symm ▸ isPrincipal_add_omega0_opow β
  have hU := fun hp => fs_uniformly_prime_of_principal M hc ha hCan (hP hp)
  have hR := fun hp => (UniformlyBorelPrime.prime (hU hp) : BorelPrime.{z} _).regular
  have rP : BorelRegular.{z} (FS M.L a) → IsCountableOmegaPower a := fs_power_of_regular M hc ha hCan
  refine ⟨⟨hU,fun hu => rP ((UniformlyBorelPrime.prime hu : BorelPrime.{z} _).regular)⟩,
    ⟨fun hp => (hU hp).prime,fun hr => rP hr.regular⟩,⟨hR,rP⟩,?_,?_⟩
  · intro Y _ _ _ R hEqR hA
    exact fs_primeTo_iff_leading_power M hc ha hCan R hEqR hA
  · intro hp Y _ _ _ R he hA f hf
    exact fs_analytic_constant_or_reduction M hc ha hCan (hP hp) R he hA f hf

#print axioms fs_uniformly_prime_of_principal
#print axioms fs_power_of_regular
#print axioms printed_powers_of_omega_4_3_2_of_canonization

end
end InvariantsUniversality.Chapter4.FiberTests
end

section
universe u f z

namespace InvariantsUniversality.Chapter4.FiberTests
open Set Order Ordinal MeasureTheory
open Chapter4.Interval

noncomputable section

/-- The cut arithmetic only needs an ordinal and its leading principal term. -/
def CofinalityCut (a b : Ordinal.{u}) : Prop := ∀ j<b, j+b≤a

theorem cofinalityCut_antitone {a b c : Ordinal.{u}} (h : b≤c)
    (hc : CofinalityCut a c) : CofinalityCut a b := by
  intro j hj
  exact (add_le_add_right h j).trans (hc j (hj.trans_le h))

private theorem cofinality_absorb {l r : Ordinal.{u}}
    (hp : IsPrincipal (·+·) l) (hr : r<l) (n : ℕ) :
    r + l * (↑(n+1) : Ordinal.{u}) = l * (↑(n+1) : Ordinal.{u}) := by
  rw [Nat.cast_succ, Nat.cast_add_one_comm, mul_add, mul_one, ← add_assoc, hp.add_eq_right hr]

private theorem cofinality_add_block_le {l j : Ordinal.{u}} {n k : ℕ}
    (hp : IsPrincipal (·+·) l) (hj : j<l*(↑n : Ordinal.{u})) :
    j+l*(↑(k+1) : Ordinal.{u})≤l*(↑(n+k) : Ordinal.{u}) := by
  obtain ⟨q,hq,r,hr,rfl⟩ := Ordinal.lt_mul_iff.mp hj
  rw [add_assoc,cofinality_absorb hp hr,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (show 0≤l from zero_le)
  rw [Nat.cast_succ,Nat.cast_add_one_comm,←add_assoc,Nat.cast_add]
  exact add_le_add_left (add_one_le_iff.mpr hq) _

theorem cofinalityCut_odd {l ρ b : Ordinal.{u}}
    (hp : IsPrincipal (·+·) l) (hρ : ρ<l) (m : ℕ) :
    CofinalityCut (l*(↑(2*m+1) : Ordinal.{u})+ρ) b ↔ b≤l*(↑(m+1) : Ordinal.{u}) := by
  set c := l*(↑(m+1) : Ordinal.{u}) with hc
  constructor
  · intro h
    by_contra! hb
    have hbad := h c hb
    have e : c+c = l*(↑(2*m+2) : Ordinal.{u}) := by
      rw [hc,←mul_add,←Nat.cast_add]
      congr 2
      omega
    have hlt : l*(↑(2*m+1) : Ordinal.{u}) + ρ < c+c := by
      calc
        _ < l*(↑(2*m+1) : Ordinal.{u}) + l := (add_lt_add_iff_left _).mpr hρ
        _ = c+c := by
          rw [e, show (↑(2*m+2) : Ordinal.{u}) = (↑(2*m+1) : Ordinal.{u}) + 1 by
            exact (congrArg (fun n : ℕ => (↑n : Ordinal.{u})) (show 2*m+2=(2*m+1)+1 by omega)).trans
              (Nat.cast_succ (2*m+1)),mul_add_one]
    exact hlt.not_ge ((add_le_add_right hb.le c).trans hbad)
  · intro hb
    apply cofinalityCut_antitone hb
    intro j hj
    exact (cofinality_add_block_le hp hj).trans (by
      rw [show m+1+m=2*m+1 by omega]
      exact le_self_add)

theorem cofinalityCut_even {l ρ b : Ordinal.{u}}
    (hp : IsPrincipal (·+·) l) (hρ : ρ<l) (m : ℕ) :
    CofinalityCut (l*(↑(2*(m+1)) : Ordinal.{u})+ρ) b ↔ b≤l*(↑(m+1) : Ordinal.{u})+ρ := by
  set c := l*(↑(m+1) : Ordinal.{u}) with hc
  have e : c+c = l*(↑(2*(m+1)) : Ordinal.{u}) := by
    rw [hc,←mul_add,←Nat.cast_add]
    congr 2
    omega
  constructor
  · intro h
    by_contra! hb
    have hbad := h c (lt_of_le_of_lt le_self_add hb)
    have hlt : l*(↑(2*(m+1)) : Ordinal.{u}) + ρ < c+b := by
      rw [←e,add_assoc]
      exact (add_lt_add_iff_left _).mpr hb
    exact hlt.not_ge hbad
  · intro hb
    apply cofinalityCut_antitone hb
    intro j hj
    have hj' : j<l*(↑(m+2) : Ordinal.{u}) := by
      rw [show m+2=(m+1)+1 by omega,Nat.cast_succ,mul_add_one]
      exact hj.trans ((add_lt_add_iff_left _).mpr hρ)
    rw [←add_assoc]
    have hh := cofinality_add_block_le (k:=m) hp hj'
    rw [show m+2+m=2*(m+1) by omega] at hh
    exact add_le_add_left hh ρ

#print axioms cofinalityCut_odd
#print axioms cofinalityCut_even

/-- The literal test against every Borel target and every Borel homomorphism.
    Empty targets are allowed: there is no homomorphism from the nonempty jump. -/
def BorelCofinality {F : Type f} [MeasurableSpace F]
    (L : LadderSystem.{u}) (a : Ordinal.{u}) (RF : Chapter1.Relation F) : Prop :=
  ∀ (Y : Type z) [MeasurableSpace Y] [StandardBorelSpace Y] (R : Chapter1.Relation Y),
    Equivalence R → MeasurableSet {p : Y×Y | R p.1 p.2} →
      Chapter1.Reduces RF R ∨ AllHomomorphismsForce (FS L a).rel R RF

private theorem interval_standard (L : LadderSystem.{u}) (b : Ordinal.{u}) :
    Standard (IntervalCode L b) := by
  by_cases h : b=0
  · rw [IntervalCode,ite_eq_left h]
    exact inferInstanceAs (StandardBorelSpace Unit)
  · rw [IntervalCode,ite_eq_right h]
    exact fsStandard L b

private theorem interval_borel (L : LadderSystem.{u}) (b : Ordinal.{u}) :
    BorelRel (IntervalCode L b) := by
  by_cases h : b=0
  · rw [IntervalCode,ite_eq_left h]
    change MeasurableSet {p : Unit×Unit | True}
    simpa only [ofPred_true] using (MeasurableSet.univ : MeasurableSet (univ : Set (Unit×Unit)))
  · rw [IntervalCode,ite_eq_right h]
    exact fsBorel L b

private theorem cofinality_test_interval {F : Type f} [MeasurableSpace F]
    {a : Ordinal.{u}} {L : LadderSystem.{u}} {RF : Chapter1.Relation F}
    (h : BorelCofinality.{u,f,z} L a RF) (j : Ordinal.{u}) :
    Chapter1.Reduces RF (IntervalCode L j).rel ∨
      AllHomomorphismsForce (FS L a).rel (IntervalCode L j).rel RF := by
  let C := IntervalCode L j
  let _ : StandardBorelSpace C.carrier := interval_standard L j
  let := upgradeStandardBorel C.carrier
  let Y := ULift.{z} C.carrier
  let _ : PolishSpace Y := (Homeomorph.ulift : Y ≃ₜ C.carrier).isClosedEmbedding.polishSpace
  let _ : StandardBorelSpace Y := inferInstance
  let e : Y ≃ᵐ C.carrier := MeasurableEquiv.ulift
  let R (x y : Y) : Prop := C.rel x.down y.down
  have eb : Equivalence R := ⟨fun x => C.equiv.refl x.down,C.equiv.symm,C.equiv.trans⟩
  have mR : MeasurableSet {p : Y×Y | R p.1 p.2} :=
    (interval_borel L j).preimage (e.measurable.prodMap e.measurable)
  rcases h Y R eb mR with hr | hAll
  · exact Or.inl (hr.trans ⟨e,e.measurable,fun _ _ => Iff.rfl⟩)
  · exact Or.inr (fun g hg => hAll (e.symm ∘ g)
      ⟨e.symm.measurable.comp hg.1,hg.2⟩)

private theorem from_trivial_test {F : Type f} [MeasurableSpace F]
    {a : Ordinal.{u}} {L : LadderSystem.{u}} {RF : Chapter1.Relation F}
    (ha : 0<a) (h : BorelCofinality.{u,f,z} L a RF) :
    Chapter1.Reduces RF (IntervalCode L a).rel := by
  rcases cofinality_test_interval h 0 with h0 | hAll
  · have hg : Chapter1.Reduces (IntervalCode L (0 : Ordinal.{u})).rel (IntervalCode L a).rel := by
      rw [IntervalCode,ite_eq_left rfl]
      exact trivial_reduces (IntervalCode L a)
    exact h0.trans hg
  · obtain ⟨x,f,mf,hf⟩ := hAll (fun _ => (IntervalCode L 0).point)
      ⟨measurable_const,fun _ _ _ => (IntervalCode L 0).equiv.refl _⟩
    rw [IntervalCode,ite_eq_right ha.ne']
    exact ⟨Subtype.val ∘ f,measurable_subtype_coe.comp mf,hf⟩

private theorem forcedBorel_iff_of_canonization
    {a : Ordinal.{u}} {F : Type f} {Y : Type z}
    [MeasurableSpace F] [StandardBorelSpace F]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Iio a)) (ha : 0<a)
    (hCan : ActualAnalyticCanonization M Unit)
    (RF : Chapter1.Relation F) (hF : Equivalence RF)
    (mF : MeasurableSet {p : F×F | RF p.1 p.2})
    (R : Chapter1.Relation Y) (hR : Equivalence R)
    (mR : MeasurableSet {p : Y×Y | R p.1 p.2}) :
    AllHomomorphismsForce (FS M.L a).rel R RF ↔
      Chapter1.Reduces RF (IntervalCode M.L (TargetResidual M.L R a)).rel := by
  have ar : AnalyticBorelGraph R := by
    unfold AnalyticBorelGraph
    let := upgradeStandardBorel Y
    exact mR.analyticSet
  exact (printed_all_target_and_fiber_tests_4_3_1_of_canonization.{u,z,f}
    M R hc ha hCan hR ar).2.2.1 F RF hF mF

/-- The exact all-target quantifiers reduce to a single least occupied cut,
    even for a Borel relation not itself a Friedman--Stanley degree. -/
theorem cofinalities_iff_cut_of_canonization
    {a : Ordinal.{u}} {F : Type f} [MeasurableSpace F] [StandardBorelSpace F]
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Iio a)) (ha : 0<a)
    (hCan : ActualAnalyticCanonization M Unit)
    (RF : Chapter1.Relation F) (hF : Equivalence RF)
    (mF : MeasurableSet {p : F×F | RF p.1 p.2}) :
    BorelCofinality.{u,f,z} M.L a RF ↔
      ∃ b≤a, Chapter1.Reduces RF (IntervalCode M.L b).rel ∧ CofinalityCut a b := by
  constructor
  · intro h
    let S := {b : Ordinal.{u} | b≤a ∧ Chapter1.Reduces RF (IntervalCode M.L b).rel}
    have mS : S.Nonempty := ⟨a,le_rfl,from_trivial_test ha h⟩
    let b := sInf S
    have hb : b∈S := csInf_mem mS
    refine ⟨b,hb.1,hb.2,?_⟩
    intro j hj
    let C := IntervalCode M.L j
    let _ : StandardBorelSpace C.carrier := interval_standard M.L j
    let _ : Nonempty C.carrier := ⟨C.point⟩
    have hj' : j≤a := hj.le.trans hb.1
    have test := cofinality_test_interval h j
    have hf : AllHomomorphismsForce (FS M.L a).rel C.rel RF :=
      test.resolve_left (fun hr => hj.not_ge (csInf_le (OrderBot.bddBelow S) (show j∈S from ⟨hj',hr⟩)))
    have hr := (forcedBorel_iff_of_canonization M hc ha hCan RF hF mF C.rel C.equiv
      (interval_borel M.L j)).mp hf
    have hbD : b≤TargetResidual M.L C.rel a := csInf_le (OrderBot.bddBelow S)
      (show TargetResidual M.L C.rel a∈S from ⟨targetResidual_le_height M.L C.rel C.equiv.refl a,hr⟩)
    exact (targetResidual_threshold M.L C.rel C.equiv.refl (zero_le.trans_lt hj)).mp hbD j hj'
      ⟨id,measurable_id,fun _ _ => Iff.rfl⟩
  · rintro ⟨b,_,hRead,hcut⟩ Y _ _ R hR mR
    rcases isEmpty_or_nonempty Y with he | hY
    · exact Or.inr (fun g _ => (he.false (g (FS M.L a).point)).elim)
    · by_cases hFR : Chapter1.Reduces RF R
      · exact Or.inl hFR
      · right
        apply (forcedBorel_iff_of_canonization M hc ha hCan RF hF mF R hR mR).mpr
        refine hRead.trans (intervalCodeMono M.L
          (countableOrdinalDown hc (targetResidual_le_height M.L R hR.refl a)) ?_)
        by_cases hb : b=0
        · exact hb.symm ▸ zero_le
        · refine (targetResidual_threshold M.L R hR.refl (bot_lt_iff_ne_bot.mpr hb)).mpr ?_
          intro j hj hI
          have hjb : j<b := lt_of_not_ge (fun h => by
            have hm : Chapter1.Reduces (IntervalCode M.L b).rel (IntervalCode M.L j).rel :=
              intervalCodeMono M.L (countableOrdinalDown hc hj) h
            exact hFR (hRead.trans (hm.trans hI)))
          exact hcut j hjb

#print axioms cofinalities_iff_cut_of_canonization
/-- The exact odd/even formula in 4.3.3. The quotient is the integer ceiling
    of half of the positive leading coefficient. -/
def cofinalityValue (l ρ : Ordinal.{u}) (n : ℕ) : Ordinal.{u} :=
  l * (↑((n+1)/2) : Ordinal.{u}) + (if n % 2 = 0 then ρ else 0)

theorem cofinalityCut_iff_cofinalityValue {l ρ b : Ordinal.{u}} (n : ℕ)
    (hn : 0<n) (hp : IsPrincipal (·+·) l) (hρ : ρ<l) :
    CofinalityCut (l*(↑n : Ordinal.{u})+ρ) b ↔ b≤cofinalityValue l ρ n := by
  have hh := Nat.mod_lt n (by decide : 0<2)
  by_cases he : n % 2 = 0
  · have e : n=2*((n-1)/2+1) := by omega
    have e' : (n+1)/2=(n-1)/2+1 := by omega
    rw [cofinalityValue,ite_eq_left he,e',show (l*(↑n : Ordinal.{u})+ρ)=
      l*(↑(2*((n-1)/2+1)) : Ordinal.{u})+ρ by rw [←e]]
    exact cofinalityCut_even hp hρ _
  · have e : n=2*(n/2)+1 := by omega
    have e' : (n+1)/2=n/2+1 := by omega
    rw [cofinalityValue,ite_eq_right he,add_zero,e',show (l*(↑n : Ordinal.{u})+ρ)=
      l*(↑(2*(n/2)+1) : Ordinal.{u})+ρ by rw [←e]]
    exact cofinalityCut_odd hp hρ _

theorem cofinalityValue_pos {l ρ : Ordinal.{u}} (n : ℕ) (hn : 0<n) (hl : 0<l) :
    0<cofinalityValue l ρ n := by
  unfold cofinalityValue
  have hn' : 0<(↑((n+1)/2) : Ordinal.{u}) := by
    change (↑(0:ℕ) : Ordinal.{u}) < (↑((n+1)/2) : Ordinal.{u})
    exact Nat.cast_lt.mpr (by omega)
  exact (mul_pos hl hn').trans_le le_self_add

/-- Literal 4.3.3 for the displayed leading-term decomposition. Only the
    one-kernel consequence of 4.1.1 remains as an upstream hypothesis. -/
theorem printed_largest_cofinality_4_3_3_of_canonization
    {a : Ordinal.{u}} {F : Type f} [MeasurableSpace F] [StandardBorelSpace F]
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Iio a))
    (hCan : ActualAnalyticCanonization M Unit)
    (β ρ : Ordinal.{u}) (n : ℕ) (hn : 0<n) (hρ : ρ<ω^β)
    (ha : a = ω^β * (↑n : Ordinal.{u}) + ρ)
    (RF : Chapter1.Relation F) (hF : Equivalence RF)
    (mF : MeasurableSet {p : F×F | RF p.1 p.2}) :
    BorelCofinality.{u,f,z} M.L a RF ↔
      Chapter1.Reduces RF (FS M.L (cofinalityValue (ω^β) ρ n)).rel := by
  let c := cofinalityValue (ω^β) ρ n
  have hl : 0<(ω:Ordinal.{u})^β := opow_pos β omega0_pos
  have hc0 : 0<c := cofinalityValue_pos n hn hl
  have char (b : Ordinal.{u}) : CofinalityCut a b ↔ b≤c := by
    rw [ha]
    exact cofinalityCut_iff_cofinalityValue n hn (isPrincipal_add_omega0_opow β) hρ
  have hcut : CofinalityCut a c := (char c).mpr le_rfl
  have hca : c≤a := by simpa only [zero_add] using hcut 0 hc0
  rw [cofinalities_iff_cut_of_canonization M hc (hc0.trans_le hca) hCan RF hF mF]
  have eqC : IntervalCode M.L c = FS M.L c := by
    simp only [IntervalCode,ite_eq_right hc0.ne']
  constructor
  · rintro ⟨b,_,hb,hCb⟩
    have hred : Chapter1.Reduces (IntervalCode M.L b).rel (IntervalCode M.L c).rel :=
      intervalCodeMono M.L (countableOrdinalDown hc hca) ((char b).mp hCb)
    change Chapter1.Reduces RF (FS M.L c).rel
    have hComp := hb.trans hred
    rw [eqC] at hComp
    exact hComp
  · intro h
    change Chapter1.Reduces RF (FS M.L c).rel at h
    refine ⟨c,hca,?_,hcut⟩
    rwa [eqC]

theorem exists_leading_cofinality_data {a : Ordinal.{u}} (ha : 0<a) :
    ∃ (n : ℕ) (ρ : Ordinal.{u}), 0<n ∧ ρ<ω^Ordinal.log ω a ∧
      a=ω^Ordinal.log ω a*(↑n : Ordinal.{u})+ρ := by
  let l : Ordinal.{u} := ω^Ordinal.log ω a
  have hl : 0<l := opow_pos _ omega0_pos
  obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp (div_opow_log_lt a Ordinal.one_lt_omega0)
  refine ⟨n,a%l,?_,mod_lt a hl.ne',?_⟩
  · have hpos : (↑(0:ℕ) : Ordinal.{u}) < (↑n : Ordinal.{u}) :=
      hn ▸ div_opow_log_pos ω ha.ne'
    exact Nat.cast_lt.mp hpos
  · have he : a/l = (↑n : Ordinal.{u}) := hn
    exact (div_add_mod a l).symm.trans (by rw [he])

#print axioms cofinalityCut_iff_cofinalityValue
#print axioms printed_largest_cofinality_4_3_3_of_canonization
#print axioms exists_leading_cofinality_data
theorem cofinalityValue_odd (l ρ : Ordinal.{u}) (m : ℕ) :
    cofinalityValue l ρ (2*m+1) = l*(↑(m+1) : Ordinal.{u}) := by
  rw [cofinalityValue,ite_eq_right (show ¬ (2*m+1)%2=0 by omega),add_zero,
    show (2*m+1+1)/2=m+1 by omega]

theorem cofinalityValue_even (l ρ : Ordinal.{u}) (m : ℕ) :
    cofinalityValue l ρ (2*(m+1)) = l*(↑(m+1) : Ordinal.{u})+ρ := by
  rw [cofinalityValue,ite_eq_left (show (2*(m+1))%2=0 by omega),
    show (2*(m+1)+1)/2=m+1 by omega]


end
end InvariantsUniversality.Chapter4.FiberTests
end

section
universe u v z w

namespace InvariantsUniversality.Chapter4.FiberTests
open Set Order Ordinal MeasureTheory Function
open Chapter4.Interval

noncomputable section

theorem actual_initial_interval_equiv {a : Ordinal.{u}} (M : InstantiatedPrintedIntervalTheorem a)
    {j : Ordinal.{u}} (hj : j≤a) :
    (Chapter1.Reduces (IntervalCode M.L j).rel (ActualPrefix M j)) ∧
    (Chapter1.Reduces (ActualPrefix M j) (IntervalCode M.L j).rel) := by
  by_cases he : j=0
  · subst j
    rw [IntervalCode,ite_eq_left rfl]
    let x := diagramDefault (printedDiagramSpec M.schedule)
    exact ⟨⟨fun _ => x,measurable_const,fun _ _ => iff_of_true trivial ((actualPrefixChain M).zero x x)⟩,
      ⟨fun _ => (),measurable_const,fun y z => iff_of_true ((actualPrefixChain M).zero y z) trivial⟩⟩
  · rw [IntervalCode,ite_eq_right he]
    exact M.initial j (bot_lt_iff_ne_bot.mpr he) hj

def ProductComparator {ι : Type v} {Y : ι→Type z}
    (R : ∀ i, Chapter1.Relation (Y i)) : Chapter1.Relation (∀ i,Y i) :=
  fun x y => ∀ i,R i (x i) (y i)

/-- Literal nonempty finite/countable product comparison, with actual cuts. -/
theorem printed_products_4_4_2_of_canonization {a : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Iio a)) (ha : 0<a)
    {ι : Type v} [Countable ι] [Nonempty ι] (hCan : ActualAnalyticCanonization M ι)
    {Y : ι→Type z} [∀ i,MeasurableSpace (Y i)] [∀ i,StandardBorelSpace (Y i)]
    [∀ i,Nonempty (Y i)] (R : ∀ i,Chapter1.Relation (Y i))
    (hR : ∀ i,Equivalence (R i)) (hA : ∀ i,AnalyticBorelGraph (R i)) :
    Chapter1.Reduces (FS M.L a).rel (ProductComparator R) ↔
      ∃ j : ι→Ordinal.{u}, (∀ i,j i≤a) ∧ Chapter1.cut j univ=a ∧
        ∀ i,Chapter1.Reduces (IntervalCode M.L (j i)).rel (R i) := by
  let D := ActualDiagram M
  let _ : Countable (Rank a) := hc
  let _ : PolishSpace D := diagramPolish (printedDiagramSpec M.schedule)
  let _ : BorelSpace D := actualDiagramBorel hc M
  constructor
  · intro h
    obtain ⟨f,mf,hf⟩ := (actual_prefix_to_fs ha M).trans h
    let K (i : ι) (x y : D) : Prop := R i (f x i) (f y i)
    have hK : Chapter1.AnalyticCoarsenings (ActualPrefix M a) K := by
      refine ⟨fun i => ?_,fun i => ?_,fun i x y h => (hf x y).mp h i⟩
      · have mfi : Measurable (fun x => f x i) := (measurable_pi_apply i).comp mf
        have hi := hA i
        unfold AnalyticBorelGraph at hi
        let := upgradeStandardBorel (Y i)
        exact Chapter1.analytic_preimage_measurable hi (mfi.prodMap mfi)
      · exact ⟨fun x => (hR i).refl (f x i),(hR i).symm,(hR i).trans⟩
    obtain ⟨g,j,mg,hj,hP,hCmp⟩ := hCan K hK
    have cut_rel (x y : D) :
        ActualPrefix M a x y ↔ ActualPrefix M (Chapter1.cut j univ) x y := by
      rw [← Chapter1.prefix_joint (actualPrefixChain M) hj univ]
      exact (hP x y).trans ((hf (g x) (g y)).trans ⟨
        fun h i _ => (hCmp i x y).mp (h i), fun h i => (hCmp i x y).mpr (h i trivial)⟩)
    have hb := Chapter1.cut_le_height hj univ
    have redAA : Chapter1.Reduces (FS M.L a).rel
        (IntervalCode M.L (Chapter1.cut j univ)).rel :=
      (fs_to_actual_prefix ha M).trans
        ((show Chapter1.Reduces (ActualPrefix M a) (ActualPrefix M (Chapter1.cut j univ)) from
          ⟨id,measurable_id,cut_rel⟩).trans (actual_initial_interval_equiv M hb).2)
    have hEq : Chapter1.cut j univ = a :=
      le_antisymm hb ((positiveFS_reduces_interval_iff M.L hc (fsStrictBelow_of_countable hc M.L)
        ha le_rfl hb).mp redAA)
    refine ⟨j,hj,hEq,fun i => (actual_initial_interval_equiv M (hj i)).1.trans ?_⟩
    exact ⟨fun x => f (g x) i,(measurable_pi_apply i).comp (mf.comp mg),
      fun x y => (hCmp i x y).symm⟩
  · rintro ⟨j,hj,hcut,hRead⟩
    choose f mf hf using fun i => (actual_initial_interval_equiv M (hj i)).2.trans (hRead i)
    apply (fs_to_actual_prefix ha M).trans
    refine ⟨fun x i => f i x,measurable_pi_iff.mpr mf,fun x y => ?_⟩
    have same := congrArg (fun b => ActualPrefix M b x y) hcut
    rw [←same,←Chapter1.prefix_joint (actualPrefixChain M) hj univ]
    exact ⟨fun h i => (hf i x y).mp (h i trivial),fun h i _ => (hf i x y).mpr (h i)⟩

private theorem no_positive_interval_smooth {a : Ordinal.{u}}
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) {j : Ordinal.{u}} (hja : j≤a) (hj : 0<j)
    {B : Type w} [MeasurableSpace B] [StandardBorelSpace B] :
    ¬ Chapter1.Reduces (IntervalCode L j).rel (@Eq B) := by
  let := upgradeStandardBorel B
  obtain ⟨e,me,ie⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated B
  have hE : Chapter1.Reduces (@Eq B) (FS L 0).rel := by
    rw [fs_zero]
    exact ⟨e,me,fun _ _ => ie.eq_iff.symm⟩
  rw [IntervalCode,ite_eq_right hj.ne']
  exact fun h => VirtualBaire.fs_strict_of_lt L (countableOrdinalDown hc hja) hj (h.trans hE)

/-- Arbitrary Standard Borel parameter, not just countable tags. -/
theorem printed_same_tag_sum_4_4_2_of_canonization {a : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Iio a)) (ha : 0<a)
    (hCan : ActualAnalyticCanonization M Unit)
    {Y : Type z} {B : Type w} [MeasurableSpace Y] [MeasurableSpace B]
    [StandardBorelSpace B] (p : Y→B) (mp : Measurable p)
    (R : Chapter1.Relation Y) (hR : ∀ x y,R x y → p x=p y) :
    Chapter1.Reduces (FS M.L a).rel R ↔
      ∃ b : B, Chapter1.Reduces (FS M.L a).rel (Chapter1.restrictRel R (p ⁻¹' {b})) := by
  constructor
  · rintro ⟨f,mf,hf⟩
    let A := FS M.L a
    let _ : StandardBorelSpace A.carrier := fsStandard M.L a
    let _ : Nonempty A.carrier := ⟨A.point⟩
    let _ : Nonempty B := ⟨p (f A.point)⟩
    let := upgradeStandardBorel A.carrier
    let := upgradeStandardBorel B
    have hGraph : AnalyticSet {q : B×B | q.1=q.2} := measurableSet_diagonal.analyticSet
    have hfwd : Chapter1.Reduces A.rel A.rel := ⟨id,measurable_id,fun _ _ => Iff.rfl⟩
    have hRes : TargetResidual M.L (@Eq B) a=a := by
      apply le_antisymm (targetResidual_le_height M.L (@Eq B) Eq.refl a)
      apply (targetResidual_threshold M.L (@Eq B) Eq.refl ha).mpr
      intro j hj hI
      have he : j=0 := le_antisymm (le_of_not_gt (fun hp => no_positive_interval_smooth M.L hc hj hp hI)) zero_le
      simp only [he,zero_add,le_rfl]
    have hAll := actual_one_target_lower_of_canonization hc ha M A.rel (@Eq B)
      ⟨Eq.refl,Eq.symm,Eq.trans⟩ hGraph hCan hfwd
    rw [hRes,IntervalCode,ite_eq_right ha.ne'] at hAll
    obtain ⟨x,u,mu,hu⟩ := hAll (p ∘ f) ⟨mp.comp mf,fun y z h => hR _ _ ((hf y z).mp h)⟩
    have hMem (y : A.carrier) : f (u y).val ∈ p ⁻¹' {p (f x)} := by
      change p (f (u y).val) = p (f x)
      exact (show p (f x) = p (f (u y).val) from (u y).property).symm
    refine ⟨p (f x),fun y => ⟨f (u y).val,hMem y⟩,
      (mf.comp (measurable_subtype_coe.comp mu)).subtype_mk,?_⟩
    intro y z
    exact (hu y z).trans (hf _ _)
  · rintro ⟨b,f,mf,hf⟩
    exact ⟨Subtype.val ∘ f,measurable_subtype_coe.comp mf,hf⟩

#print axioms actual_initial_interval_equiv
#print axioms printed_products_4_4_2_of_canonization
#print axioms printed_same_tag_sum_4_4_2_of_canonization

def SumComparator {ι : Type v} {Y : ι→Type z}
    (R : ∀ i, Chapter1.Relation (Y i)) : Chapter1.Relation (Sigma Y) :=
  fun x y => ∃ e : x.1=y.1, R y.1 (cast (congrArg Y e) x.2) y.2

private theorem sumComparator_mk {ι : Type v} {Y : ι→Type z}
    (R : ∀ i, Chapter1.Relation (Y i)) (i : ι) (x y : Y i) :
    SumComparator R (Sigma.mk i x) (Sigma.mk i y) ↔ R i x y := by
  constructor
  · rintro ⟨e,he⟩
    cases e
    exact he
  · exact fun h => ⟨rfl,h⟩

private theorem sum_fst_measurable {ι : Type v} {Y : ι→Type z}
    [MeasurableSpace ι] [∀ i,MeasurableSpace (Y i)] :
    Measurable (Sigma.fst : Sigma Y→ι) := by
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro i
  change MeasurableSet ((fun _ : Y i => i) ⁻¹' s)
  exact measurable_const hs

private theorem sum_mk_measurableEmbedding {ι : Type v} {Y : ι→Type z}
    [∀ i,MeasurableSpace (Y i)] (i : ι) : MeasurableEmbedding (Sigma.mk i : Y i→Sigma Y) := by
  have inj : Injective (Sigma.mk i : Y i→Sigma Y) := fun _ _ h => by cases h; rfl
  refine ⟨inj,fun s hs => (MeasurableSpace.measurableSet_iInf.mp hs) i,?_⟩
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro j
  change MeasurableSet (Sigma.mk j ⁻¹' (Sigma.mk i '' s))
  by_cases e : j=i
  · subst j
    simpa only [inj.preimage_image] using hs
  · have he : Sigma.mk j ⁻¹' (Sigma.mk i '' s) = (∅ : Set (Y j)) := by
      ext y
      refine ⟨?_,False.elim⟩
      rintro ⟨_,_,h⟩
      exact (e (congrArg Sigma.fst h).symm).elim
    rw [he]
    exact MeasurableSet.empty

/-- Literal countable disjoint union with each original summand sort, not
    only a tag on one common carrier. -/
theorem printed_countable_sum_4_4_2_of_canonization {a : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Iio a)) (ha : 0<a)
    (hCan : ActualAnalyticCanonization M Unit)
    {ι : Type v} [Countable ι] [MeasurableSpace ι] [StandardBorelSpace ι]
    {Y : ι→Type z} [∀ i,MeasurableSpace (Y i)] (R : ∀ i,Chapter1.Relation (Y i)) :
    Chapter1.Reduces (FS M.L a).rel (SumComparator R) ↔
      ∃ i, Chapter1.Reduces (FS M.L a).rel (R i) := by
  rw [printed_same_tag_sum_4_4_2_of_canonization M hc ha hCan Sigma.fst sum_fst_measurable
    (SumComparator R) (fun _ _ h => h.1)]
  constructor
  · rintro ⟨i,f,mf,hf⟩
    have hex (x : (FS M.L a).carrier) : ∃ y : Y i, Sigma.mk i y=(f x).val := by
      have e : (f x).val.1=i := (f x).property
      generalize hp : (f x).val = q at e ⊢
      rcases q with ⟨j,y⟩
      change j=i at e
      subst j
      exact ⟨y,rfl⟩
    choose g hg using hex
    have he : Sigma.mk i ∘ g=Subtype.val ∘ f := funext hg
    refine ⟨i,g,(sum_mk_measurableEmbedding i).measurable_comp_iff.mp
      (he.symm ▸ measurable_subtype_coe.comp mf),fun x y => ?_⟩
    have h := hf x y
    change (FS M.L a).rel x y ↔ SumComparator R (f x).val (f y).val at h
    rw [←hg x,←hg y,sumComparator_mk] at h
    exact h
  · rintro ⟨i,f,mf,hf⟩
    exact ⟨i,fun x => ⟨Sigma.mk i (f x),rfl⟩,
      ((sum_mk_measurableEmbedding i).measurable.comp mf).subtype_mk,
      fun x y => (hf x y).trans (sumComparator_mk R i _ _).symm⟩

#print axioms printed_countable_sum_4_4_2_of_canonization

end
end InvariantsUniversality.Chapter4.FiberTests
end
section
universe u v w z f

namespace InvariantsUniversality.Chapter4.FiberTests
open Set Order Ordinal MeasureTheory Function Topology
open Chapter4.Interval

theorem printed_powers_of_omega_4_3_2 {a : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Iio a)) (ha : 0<a) :
    (IsCountableOmegaPower a ↔ UniformlyBorelPrime (FS M.L a)) ∧
    (IsCountableOmegaPower a ↔ BorelPrime.{z} (FS M.L a)) ∧
    (IsCountableOmegaPower a ↔ BorelRegular.{z} (FS M.L a)) ∧
    (∀ (Y : Type z) [MeasurableSpace Y] [StandardBorelSpace Y]
      (R : Chapter1.Relation Y), Equivalence R → AnalyticBorelGraph R →
      (AllHomomorphismsForce (FS M.L a).rel R (FS M.L a).rel ↔
        ¬ Chapter1.Reduces (FS M.L (ω^Ordinal.log ω a)).rel R)) ∧
    (IsCountableOmegaPower a → ∀ (Y : Type z) [MeasurableSpace Y]
      [StandardBorelSpace Y] (R : Chapter1.Relation Y),
      Equivalence R → AnalyticBorelGraph R → ∀ f : (FS M.L a).carrier→Y,
      Homomorphism (FS M.L a).rel R f →
      ∃ g : (FS M.L a).carrier→(FS M.L a).carrier, Measurable g ∧
        (∀ x y,(FS M.L a).rel x y ↔ (FS M.L a).rel (g x) (g y)) ∧
        ((∀ x y,R (f (g x)) (f (g y))) ∨
          (∀ x y,(FS M.L a).rel x y ↔ R (f (g x)) (f (g y))))) := by
  obtain ⟨hUniform,hPrime,hRegular,hLead,hCopies⟩ :=
    printed_powers_of_omega_4_3_2_of_canonization M hc ha (actual_analytic_canonization_of_411 hc ha M)
  refine ⟨hUniform,hPrime,hRegular,?_,?_⟩
  · intro Y _ _ R hR hAnalytic
    by_cases hY : Nonempty Y
    · let _ : Nonempty Y := hY
      exact hLead Y R hR hAnalytic
    · constructor
      · rintro _ ⟨f,_,_⟩
        exact hY ⟨f (FS M.L (ω^Ordinal.log ω a)).point⟩
      · intro _ f _
        exact (hY ⟨f (FS M.L a).point⟩).elim
  · intro hPow Y _ _ R hR hAnalytic f hf
    let _ : Nonempty Y := ⟨f (FS M.L a).point⟩
    exact hCopies hPow Y R hR hAnalytic f hf

theorem printed_largest_cofinality_4_3_3
    {a : Ordinal.{u}} {F : Type f} [MeasurableSpace F] [StandardBorelSpace F]
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Iio a))
    (β ρ : Ordinal.{u}) (n : ℕ) (hn : 0<n) (hρ : ρ<ω^β)
    (ha : a = ω^β * (↑n : Ordinal.{u}) + ρ)
    (RF : Chapter1.Relation F) (hF : Equivalence RF)
    (mF : MeasurableSet {p : F×F | RF p.1 p.2}) :
    BorelCofinality.{u,f,z} M.L a RF ↔
      Chapter1.Reduces RF (FS M.L (cofinalityValue (ω^β) ρ n)).rel := by
  have hn' : (0 : Ordinal.{u}) < (↑n : Ordinal.{u}) := Nat.cast_lt.mpr hn
  have hPos : 0<a := by
    rw [ha]
    exact (mul_pos (opow_pos β omega0_pos) hn').trans_le le_self_add
  exact printed_largest_cofinality_4_3_3_of_canonization M hc (actual_analytic_canonization_of_411 hc hPos M) β ρ n hn hρ ha RF hF mF

theorem printed_products_4_4_2 {a : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Iio a)) (ha : 0<a)
    {ι : Type v} [Countable ι] [Nonempty ι]
    {Y : ι→Type z} [∀ i,MeasurableSpace (Y i)] [∀ i,StandardBorelSpace (Y i)]
    [∀ i,Nonempty (Y i)] (R : ∀ i,Chapter1.Relation (Y i))
    (hR : ∀ i,Equivalence (R i)) (hA : ∀ i,AnalyticBorelGraph (R i)) :
    Chapter1.Reduces (FS M.L a).rel (ProductComparator R) ↔
      ∃ j : ι→Ordinal.{u}, (∀ i,j i≤a) ∧ Chapter1.cut j univ=a ∧
        ∀ i,Chapter1.Reduces (IntervalCode M.L (j i)).rel (R i) :=
  printed_products_4_4_2_of_canonization M hc ha (actual_analytic_canonization_of_411 hc ha M) R hR hA

theorem printed_same_tag_sum_4_4_2 {a : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Iio a)) (ha : 0<a)
    {Y : Type z} {B : Type w} [MeasurableSpace Y] [MeasurableSpace B]
    [StandardBorelSpace B] (p : Y→B) (mp : Measurable p)
    (R : Chapter1.Relation Y) (hR : ∀ x y,R x y → p x=p y) :
    Chapter1.Reduces (FS M.L a).rel R ↔
      ∃ b : B, Chapter1.Reduces (FS M.L a).rel (Chapter1.restrictRel R (p ⁻¹' {b})) :=
  printed_same_tag_sum_4_4_2_of_canonization M hc ha (actual_analytic_canonization_of_411 hc ha M) p mp R hR

theorem printed_countable_sum_4_4_2 {a : Ordinal.{u}}
    (M : InstantiatedPrintedIntervalTheorem a) (hc : Countable (Iio a)) (ha : 0<a)
    {ι : Type v} [Countable ι] [MeasurableSpace ι] [StandardBorelSpace ι]
    {Y : ι→Type z} [∀ i,MeasurableSpace (Y i)] (R : ∀ i,Chapter1.Relation (Y i)) :
    Chapter1.Reduces (FS M.L a).rel (SumComparator R) ↔
      ∃ i, Chapter1.Reduces (FS M.L a).rel (R i) :=
  printed_countable_sum_4_4_2_of_canonization M hc ha (actual_analytic_canonization_of_411 hc ha M) R

end InvariantsUniversality.Chapter4.FiberTests
#print axioms InvariantsUniversality.Chapter4.FiberTests.printed_powers_of_omega_4_3_2
#print axioms InvariantsUniversality.Chapter4.FiberTests.printed_largest_cofinality_4_3_3
#print axioms InvariantsUniversality.Chapter4.FiberTests.printed_products_4_4_2
#print axioms InvariantsUniversality.Chapter4.FiberTests.printed_same_tag_sum_4_4_2
#print axioms InvariantsUniversality.Chapter4.FiberTests.printed_countable_sum_4_4_2
end
