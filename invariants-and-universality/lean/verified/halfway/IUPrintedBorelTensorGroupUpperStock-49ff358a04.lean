module
public import IUPrintedBorelTensorPairingStock
public import IUPrintedBorelTensorRectangleStock
public import JointGroupsGuestCenterExact
public import JointGroupsBoundedTensorUpperExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical Cardinal Coordinates LevelDivision.Code LevelDivision SuccessiveRoots commutatorElement IsMulCommutative
open Function Set MeasureTheory Cardinal Coordinates SuccessiveRoots KunenBorel LevelDivision LevelDivision.Code
open IU.Root.Ch17.JointGroups
noncomputable section

theorem fixedAmbientDivisibleBy : Nonempty (DivisibleBy FixedAmbient ℤ) :=
  ⟨divisibleByOfSMulRightSurj FixedAmbient ℤ (fun {_} hn x=>divisible_int fixedAmbient_divisible _ hn x)⟩

scoped instance fixedAmbient_divisibleInt : DivisibleBy FixedAmbient ℤ :=
  fixedAmbientDivisibleBy.some

/-- The center is embedded into two copies of the actual fixed Borel
ambient group. The second copy is passive on the derived subgroup. -/
theorem fixedBorelCenter {G : Type} [Group G] (hg : ClassTwo G)
    (hG : #G≤Cardinal.continuum) (d : commutator G→*Multiplicative FixedAmbient)
    (id : Injective d) :
    ∃ s : Subgroup.center G→*Multiplicative (FixedAmbient×FixedAmbient),Injective s ∧
      ∀ a b : G,s (commutatorCentralMark hg a b)=Multiplicative.ofAdd ((d (commutatorUnit a b)).toAdd,0) := by
  let A := Additive (Subgroup.center G)
  let C := coreInCenter G
  let t : C→+FixedAmbient := d.toAdditive.comp (coreToDerived G)
  have it : Injective t := id.comp (coreToDerived_injective G)
  obtain ⟨u,hu⟩ := divisible_extend_subgroup (A:=A) (D:=FixedAmbient) C t
  let q := QuotientAddGroup.mk' C
  have hcard : #(A ⧸ C)≤Cardinal.continuum :=
    (Cardinal.mk_le_of_surjective (QuotientAddGroup.mk'_surjective C)).trans
      ((Cardinal.mk_subtype_le _).trans hG)
  obtain ⟨v,hv⟩ := fixedAmbient_embedding (A ⧸ C) hcard
  let s := u.prod (v.comp q)
  have is : Injective s := (injective_iff_map_eq_zero s).mpr (fun a ha=>by
    have hq : q a=0 := hv (by rw [map_zero]; exact congrArg Prod.snd ha)
    have hC : a∈C := (QuotientAddGroup.eq_zero_iff a).mp hq
    let c : C := ⟨a,hC⟩
    have htc : t c=0 := (hu c).symm.trans (congrArg Prod.fst ha)
    exact congrArg Subtype.val (it (htc.trans (map_zero t).symm)))
  refine ⟨s.toMultiplicative,is,fun a b=>?_⟩
  let c : C := ⟨Additive.ofMul (commutatorCentralMark hg a b),(commutatorUnit a b).property⟩
  change s c.val=(t c,0)
  apply Prod.ext (hu c)
  change v (q c)=0
  rw [show q c=0 from (QuotientAddGroup.eq_zero_iff _).mpr c.property,map_zero]

def fixedBorelPairing {W : Type} [AddCommGroup W] [MeasurableSpace W]
    (bw : BorelAddStructure W) (T : W→+W→+FixedAmbient)
    (mT : Measurable (fun p : W×W=>T p.1 p.2)) : BorelGroupHost.{0} := by
  let _ := bw.std
  let bd := baddFixedAmbient.prod baddFixedAmbient
  let _ := bd.std
  let U := passiveTensor (E:=FixedAmbient) T
  exact bpairGroup U bw.add bw.add bd.add bw.neg bw.neg bd.neg (mT.prodMk measurable_const)

theorem fixedBorelPairing_classTwo {W : Type} [AddCommGroup W] [MeasurableSpace W]
    (bw : BorelAddStructure W) (T : W→+W→+FixedAmbient)
    (mT : Measurable (fun p : W×W=>T p.1 p.2)) :
    ClassTwo (fixedBorelPairing bw T mT).carrier :=
  PairingGroup.classTwo

theorem fixedBorelPairing_lifts {G W : Type} [Group G] [AddCommGroup W]
    (hg : ClassTwo G) (hG : #G≤Cardinal.continuum)
    (d : commutator G→*Multiplicative FixedAmbient) (id : Injective d)
    (T : W→+W→+FixedAmbient) (l r : Additive (CenterQuotient G)→+W) (il : Injective l)
    (h : ∀ a b,T (l a) (r b)-T (l b) (r a)=commutatorForm hg d a b) :
    ∃ f : G→*PairingGroup (passiveTensor (E:=FixedAmbient) T),Injective f := by
  obtain ⟨s,hs,hsd⟩ := fixedBorelCenter hg hG d id
  exact pairing_lifts_matching_group hg d s hs hsd T l r il h

theorem fixedBorel_unrestricted_group_upper {K : Type} (hk : ℵ₀≤#K) (hkc : #K≤Cardinal.continuum)
    (hK : Kunen K) :
    ∃ B : BorelGroupHost.{0},ClassTwo B.carrier ∧
      ∀ (G : Type) [Group G],ClassTwo G→#G≤#K→∃ f : G→*B.carrier,Injective f := by
  obtain ⟨T,mT,hT⟩ := fixed_borel_integral_rectangle hk hkc hK
  let B := fixedBorelPairing (baddTensorInput 1) T mT
  refine ⟨B,fixedBorelPairing_classTwo _ T mT,?_⟩
  intro G _ hg hs
  let _ : CommGroup (CenterQuotient G) := centerQuotientCommGroup hg
  let _ : CommGroup (commutator G) := derivedCommGroup hg
  let V := Additive (CenterQuotient G)
  have hV : #V≤#K :=
    (Cardinal.mk_le_of_surjective (QuotientGroup.mk'_surjective (Subgroup.center G))).trans hs
  have hD : #(Additive (commutator G))≤Cardinal.continuum :=
    ((Cardinal.mk_subtype_le _).trans hs).trans hkc
  obtain ⟨d₀,id⟩ := fixedAmbient_embedding _ hD
  let d := d₀.toMultiplicative
  let c := commutatorForm hg d
  obtain ⟨S,⟨P⟩⟩ := abelian_has_cyclic_stages hk hV
  obtain ⟨F,hF⟩ := P.split_alternating c (commutatorForm_alternating hg d)
  obtain ⟨l,r,il,_,hr⟩ := hT V V hV hV F
  exact fixedBorelPairing_lifts hg (hs.trans hkc) d id T l r il (fun a b=>by rw [hr,hr,hF])

#print axioms fixedBorel_unrestricted_group_upper

end
end InvariantsUniversality.BorelTensors
