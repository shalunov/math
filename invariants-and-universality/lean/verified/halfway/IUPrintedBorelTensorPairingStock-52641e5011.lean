module
public import JointGroupsBoundedPairingExact
public import FixedBorelIntegralTensorExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical Cardinal
open Set Function MeasureTheory MeasurableSpace
open IU.Root.Ch17.JointGroups InvariantsUniversality.LevelDivision
noncomputable section
universe u v w

/-- Standard Borel group on its actual carrier. Guests need no measurable structure. -/
structure BorelGroupHost where
  carrier : Type u
  group : Group carrier
  measurableSpace : MeasurableSpace carrier
  standard : @StandardBorelSpace carrier measurableSpace
  mul_measurable : let _ := group; let _ := measurableSpace
    Measurable (fun p : carrier×carrier=>p.1*p.2)
  inv_measurable : let _ := group; let _ := measurableSpace
    Measurable (fun p : carrier=>p⁻¹)

attribute [instance] BorelGroupHost.group BorelGroupHost.measurableSpace BorelGroupHost.standard

section Pair
variable {L : Type u} {R : Type v} {D : Type w} [AddCommGroup L] [AddCommGroup R] [AddCommGroup D]
  [MeasurableSpace L] [MeasurableSpace R] [MeasurableSpace D]
  [StandardBorelSpace L] [StandardBorelSpace R] [StandardBorelSpace D]
  (T : L→+R→+D)

def bpairEquiv : PairingGroup T ≃ (L×R)×D where
  toFun x := ((x.left,x.right),x.center)
  invFun p := ⟨p.1.1,p.1.2,p.2⟩
  left_inv := fun x=>by cases x; rfl
  right_inv := fun _=>rfl

local instance : MeasurableSpace (PairingGroup T) := MeasurableSpace.comap (bpairEquiv T) inferInstance

def bpairMeasurableEquiv : PairingGroup T ≃ᵐ ((L×R)×D) where
  toEquiv := bpairEquiv T
  measurable_toFun := comap_measurable _
  measurable_invFun := measurable_comap_iff.2 (by change Measurable ((bpairEquiv T) ∘ (bpairEquiv T).symm); rw [Equiv.self_comp_symm]; exact measurable_id)

theorem bpair_standard : StandardBorelSpace (PairingGroup T) :=
  measuredModelOfEquiv (bpairEquiv T)

variable (hL : Measurable (fun p : L×L=>p.1+p.2)) (hR : Measurable (fun p : R×R=>p.1+p.2))
  (hD : Measurable (fun p : D×D=>p.1+p.2)) (nL : Measurable (fun p : L=>-p))
  (nR : Measurable (fun p : R=>-p)) (nD : Measurable (fun p : D=>-p))
  (hT : Measurable (fun p : L×R=>T p.1 p.2))

def bpairGroup : BorelGroupHost where
  carrier := PairingGroup T
  group := inferInstance
  measurableSpace := inferInstance
  standard := bpair_standard T
  mul_measurable := by
    let e := bpairMeasurableEquiv T
    apply measurable_comap_iff.2
    change Measurable (fun p : PairingGroup T×PairingGroup T=>e (p.1*p.2))
    have m₁ := e.measurable.comp (measurable_fst : Measurable (Prod.fst : PairingGroup T×PairingGroup T→_))
    have m₂ := e.measurable.comp (measurable_snd : Measurable (Prod.snd : PairingGroup T×PairingGroup T→_))
    exact ((hL.comp (m₁.fst.fst.prodMk m₂.fst.fst)).prodMk
      (hR.comp (m₁.fst.snd.prodMk m₂.fst.snd))).prodMk
      (hD.comp ((hD.comp (m₁.snd.prodMk m₂.snd)).prodMk (hT.comp (m₁.fst.fst.prodMk m₂.fst.snd))))
  inv_measurable := by
    let e := bpairMeasurableEquiv T
    apply measurable_comap_iff.2
    change Measurable (fun x : PairingGroup T=>e (x⁻¹))
    have m := e.measurable
    exact ((nL.comp m.fst.fst).prodMk (nR.comp m.fst.snd)).prodMk
      (hD.comp ((nD.comp m.snd).prodMk (hT.comp m.fst)))

end Pair

/-- Restriction to a Borel subgroup retains the actual group law. -/
def bgroupSubgroup (B : BorelGroupHost.{u}) (U : Subgroup B.carrier) (mU : MeasurableSet (U : Set B.carrier)) :
    BorelGroupHost.{u} where
  carrier := U
  group := inferInstance
  measurableSpace := inferInstance
  standard := mU.standardBorel
  mul_measurable := (B.mul_measurable.comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd))).subtype_mk
  inv_measurable := (B.inv_measurable.comp measurable_subtype_coe).subtype_mk

theorem bgroupPow_measurable (B : BorelGroupHost.{u}) (n : ℕ) :
    Measurable (fun x : B.carrier=>x^n) := by
  induction n with
  | zero => simpa only [pow_zero] using (measurable_const : Measurable (fun _ : B.carrier=>(1 : B.carrier)))
  | succ n ih => simpa only [pow_succ,Function.comp_def,id_eq] using B.mul_measurable.comp (ih.prodMk measurable_id)

theorem bgroupExponentSlice_measurable (B : BorelGroupHost.{u}) (n : ℕ) :
    MeasurableSet {x : B.carrier | x^n=1} :=
  (bgroupPow_measurable B n) (measurableSet_singleton 1)

theorem bgroupCommTest_measurable (B : BorelGroupHost.{u}) (q : B.carrier) :
    MeasurableSet {p : B.carrier×B.carrier | p.1*p.2*(p.2*p.1)⁻¹=q} := by
  have ml := B.mul_measurable
  have mr := B.mul_measurable.comp (measurable_snd.prodMk measurable_fst :
    Measurable (fun p : B.carrier×B.carrier=>(p.2,p.1)))
  exact (B.mul_measurable.comp (ml.prodMk (B.inv_measurable.comp mr))) (measurableSet_singleton q)

#print axioms bpairGroup
#print axioms bgroupExponentSlice_measurable
#print axioms bgroupCommTest_measurable

end
end InvariantsUniversality.BorelTensors
