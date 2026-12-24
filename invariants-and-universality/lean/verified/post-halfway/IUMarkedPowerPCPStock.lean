import IUMarkedFreezeTheorem947Stock

namespace InvariantsUniversality.MarkedRank
open Set Function MeasureTheory
open MarkedRoster (Marked T)
open scoped Classical
noncomputable section

def powerCoordinate (n : ℕ) : Type := coordinate (Nat.unpair n).2
instance (n : ℕ) : MeasurableSpace (powerCoordinate n) := inferInstanceAs
  (MeasurableSpace (coordinate (Nat.unpair n).2))
instance (n : ℕ) : StandardBorelSpace (powerCoordinate n) := inferInstanceAs
  (StandardBorelSpace (coordinate (Nat.unpair n).2))

abbrev PowerAmbient := ∀ n,powerCoordinate n

def powerCoordinateER (n : ℕ) : Setoid (powerCoordinate n) := coordinateER (Nat.unpair n).2

theorem coordinate_cast_apply (a : Ambient) {i j : ℕ} (h : i=j) :
    (h ▸ a i : coordinate j) = a j := by
  subst j
  rfl

theorem coordinate_cast_respects {i j : ℕ} (h : i=j) (a b : coordinate i) :
    coordinateER i a b ↔ coordinateER j (h ▸ a) (h ▸ b) := by
  subst j
  rfl

theorem coordinate_cast_cancel {i j : ℕ} (h : i=j) (a : coordinate i) :
    (h.symm ▸ (h ▸ a : coordinate j) : coordinate i) = a := by
  subst j
  rfl

def unpackPowerRow (x : PowerAmbient) (r : ℕ) : Ambient :=
  fun i=> (show (Nat.unpair (Nat.pair r i)).2=i from by simp) ▸ x (Nat.pair r i)

theorem measurable_coordinate_cast {A : Type*} [MeasurableSpace A] {i j : ℕ}
    (h : i=j) {f : A→coordinate i} (hf : Measurable f) :
    Measurable (fun x=>h ▸ f x : A→coordinate j) := by
  subst j
  exact hf

theorem measurable_unpackPowerRow (r : ℕ) :
    Measurable (fun x : PowerAmbient=>unpackPowerRow x r) := by
  apply measurable_pi_iff.mpr
  intro i
  exact measurable_coordinate_cast (by simp) (measurable_pi_apply (Nat.pair r i))

def packPower (x : ℕ→Ambient) : PowerAmbient :=
  fun n=>x (Nat.unpair n).1 (Nat.unpair n).2

theorem measurable_packPower : Measurable packPower :=
  measurable_pi_iff.mpr fun n=>(measurable_pi_apply (Nat.unpair n).2).comp
    (measurable_pi_apply (Nat.unpair n).1)

theorem unpack_packPower (x : ℕ→Ambient) (r : ℕ) :
    unpackPowerRow (packPower x) r = x r := by
  funext i
  unfold unpackPowerRow packPower
  exact (coordinate_cast_apply _ (show (Nat.unpair (Nat.pair r i)).2=i from by simp)).trans
    (congrFun (congrArg x (show (Nat.unpair (Nat.pair r i)).1=r from by simp)) i)

def validPowerPCP : Set PowerAmbient := {x | ∀ r, unpackPowerRow x r ∈ validPCPStar}

abbrev PowerPCPSpace := {x // x∈validPowerPCP}
def powerPCPComparison (x y : PowerPCPSpace) : Prop :=
  ∀ n,powerCoordinateER n (x.val n) (y.val n)

def unpackPowerPCP (x : PowerPCPSpace) : ℕ→PCPSpace :=
  fun r=>⟨unpackPowerRow x.val r,x.property r⟩

theorem measurable_unpackPowerPCP : Measurable unpackPowerPCP :=
  measurable_pi_iff.mpr fun r=>
    ((measurable_unpackPowerRow r).comp measurable_subtype_coe).subtype_mk

def packPowerPCP (x : ℕ→PCPSpace) : PowerPCPSpace :=
  ⟨packPower (fun r=>(x r).val),fun r=>by simpa only [unpack_packPower] using (x r).property⟩

theorem measurable_packPowerPCP : Measurable packPowerPCP := by
  apply Measurable.subtype_mk
  exact measurable_packPower.comp (measurable_pi_iff.mpr fun r=>
    measurable_subtype_coe.comp (measurable_pi_apply r))

theorem unpack_packPowerPCP (x : ℕ→PCPSpace) (r : ℕ) :
    unpackPowerPCP (packPowerPCP x) r=x r := by
  apply Subtype.ext
  exact unpack_packPower (fun i=>(x i).val) r

theorem powerPCP_exact (x y : PowerPCPSpace) :
    powerPCPComparison x y ↔ ∀ r,pcpComparison (unpackPowerPCP x r) (unpackPowerPCP y r) := by
  have h (r i : ℕ) : powerCoordinateER (Nat.pair r i) (x.val (Nat.pair r i)) (y.val (Nat.pair r i)) ↔
      coordinateER i (unpackPowerRow x.val r i) (unpackPowerRow y.val r i) := by
    exact coordinate_cast_respects (by simp) _ _
  constructor
  · intro hxy r i
    exact (h r i).mp (hxy (Nat.pair r i))
  · intro hxy n
    obtain ⟨⟨r,i⟩,rfl⟩ := Nat.pairEquiv.surjective n
    exact (h r i).mpr (hxy r i)

theorem literal_power_PCPStar : IsPCPStar powerCoordinateER validPowerPCP := by
  refine ⟨?_,fun n=>measurable_coordinateER (Nat.unpair n).2,?_⟩
  · rw [show validPowerPCP = ⋂ r : ℕ,(fun x=>unpackPowerRow x r) ⁻¹' validPCPStar by
      ext z; simp [validPowerPCP]]
    exact MeasurableSet.iInter fun r=>measurable_validPCPStar.preimage (measurable_unpackPowerRow r)
  · intro x n
    obtain ⟨⟨r,i⟩,rfl⟩ := Nat.pairEquiv.surjective n
    let h : (Nat.unpair (Nat.pair r i)).2=i := by simp
    let f : coordinate i→powerCoordinate (Nat.pair r i) :=
      fun d=> @Eq.rec ℕ i (fun j _=>coordinate j) d _ h.symm
    refine ((pcpComparison_projection_countable (unpackPowerPCP x r) i).image f).mono ?_
    rintro d ⟨z,hxz,rfl⟩
    refine ⟨(unpackPowerPCP z r).val i,
      ⟨unpackPowerPCP z r,(powerPCP_exact _ _).mp hxz r,rfl⟩,?_⟩
    exact coordinate_cast_cancel h (z.val (Nat.pair r i))

theorem powerPCP_markedPower : MarkedFreeze.BorelRed powerPCPComparison MarkedFreeze.actualTPower ∧
    MarkedFreeze.BorelRed MarkedFreeze.actualTPower powerPCPComparison := by
  refine ⟨⟨fun x r=>unpackPCP (unpackPowerPCP x r),measurable_pi_iff.mpr fun r=>?_ ,?_⟩,
    ⟨fun x=>packPowerPCP (fun r=>packPCP (x r)),?_ ,?_⟩⟩
  · exact measurable_unpackPCP.comp ((measurable_pi_apply r).comp measurable_unpackPowerPCP)
  · intro a b
    exact (powerPCP_exact a b).trans (forall_congr' fun r=>pcpComparison_exact _ _)
  · exact measurable_packPowerPCP.comp
      (measurable_pi_iff.mpr fun r=>measurable_packPCP.comp (measurable_pi_apply r))
  · intro a b
    rw [powerPCP_exact]
    unfold MarkedFreeze.actualTPower
    exact forall_congr' fun r=>by
      rw [unpack_packPowerPCP,unpack_packPowerPCP,pcpComparison_exact,unpack_pack,unpack_pack]

theorem markedPower_to_jOne : MarkedFreeze.BorelRed MarkedFreeze.actualTPower jOne := by
  obtain ⟨f,hf,hRed⟩ := marked_to_jOne
  refine ⟨fun x=>joinRanges (fun n=>f (x n)),measurable_joinRanges.comp
    (measurable_pi_iff.mpr fun n=>hf.comp (measurable_pi_apply n)),fun a b=>?_⟩
  exact (forall_congr' fun n=>hRed (a n) (b n)).trans (joinRanges_exact _ _).symm

end
end InvariantsUniversality.MarkedRank

#print axioms InvariantsUniversality.MarkedRank.literal_power_PCPStar
#print axioms InvariantsUniversality.MarkedRank.powerPCP_markedPower
#print axioms InvariantsUniversality.MarkedRank.markedPower_to_jOne
