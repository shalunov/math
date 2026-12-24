module
public import IUPrintedBorelTensorGroupUpperStock

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical Cardinal Coordinates LevelDivision.Code LevelDivision SuccessiveRoots commutatorElement
open Function Set MeasureTheory Cardinal Coordinates SuccessiveRoots KunenBorel LevelDivision LevelDivision.Code
open IU.Root.Ch17.JointGroups
noncomputable section

set_option maxHeartbeats 500000 in
theorem fixedBorel_bounded_pairing_of_rectangle {K W : Type} [AddCommGroup W] [MeasurableSpace W] (hk : ℵ₀≤#K) (hkc : #K≤Cardinal.continuum)
    (T : W→+W→+FixedAmbient)
    (mT : Measurable (fun p : W×W=>T p.1 p.2)) (hT : RectExact K _ T)
    (n : ℕ) (hn : 0<n) :
    ∃ (T : killedBy W n→+killedBy W n→+FixedAmbient),
      Measurable (fun p : killedBy W n×killedBy W n=>T p.1 p.2) ∧
      ∀ (G : Type) [Group G],ClassTwo G→ExponentDivides n (commutator G)→#G≤#K→
         ∃ f : G→*PairingGroup (passiveTensor (E:=FixedAmbient) T),Injective f := by
  let U := formPullback (killedBy W n).subtype (killedBy W n).subtype T
  have mU : Measurable (fun p : killedBy W n×killedBy W n=>U p.1 p.2) :=
    mT.comp ((measurable_subtype_coe.comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd))
  refine ⟨U,mU,?_⟩
  intro G _ hg hd hs
  let _ : CommGroup (CenterQuotient G) := centerQuotientCommGroup hg
  let _ : CommGroup (commutator G) := derivedCommGroup hg
  let V := Additive (CenterQuotient G)
  have hV : #V≤#K :=
    (Cardinal.mk_le_of_surjective (QuotientGroup.mk'_surjective (Subgroup.center G))).trans hs
  have hnV (a : V) : n • a=0 := centerQuotient_exponent_of_derived hg hd a.toMul
  have hD : #(Additive (commutator G))≤Cardinal.continuum :=
    ((Cardinal.mk_subtype_le _).trans hs).trans hkc
  obtain ⟨d₀,id⟩ := fixedAmbient_embedding _ hD
  let d := d₀.toMultiplicative
  let c := commutatorForm hg d
  obtain ⟨F,hF⟩ := split_bounded_alternating hk hV hn hnV c (commutatorForm_alternating hg d)
  obtain ⟨l,r,il,_,hr⟩ := hT V V hV hV F
  let cap (f : V→+W) : V→+killedBy W n :=
    f.codRestrict _ (fun a=>mem_killedBy.2 (by rw [←map_nsmul,hnV,map_zero]))
  refine fixedBorelPairing_lifts hg (hs.trans hkc) d id U (cap l) (cap r) (fun _ _ e=>il (congrArg Subtype.val e)) ?_
  intro a b
  change T (l a) (r b)-T (l b) (r a)=c a b
  rw [hr,hr,hF]

def fixedBorelExponentSlice {W : Type} [AddCommGroup W] [MeasurableSpace W]
    (bw : BorelAddStructure W) (T : W→+W→+FixedAmbient)
    (mT : Measurable (fun p : W×W=>T p.1 p.2))
    {n e : ℕ} (hn : ∀ x : W,n • x=0) (dn : n∣e) (dc : n∣e.choose 2) : BorelGroupHost.{0} := by
  let B := fixedBorelPairing bw T mT
  let U : Subgroup B.carrier := BoundedSlice (E:=FixedAmbient) T hn dn
  have eq : (U : Set B.carrier)={x : B.carrier | x^e=1} :=
    Set.ext (boundedSlice_iff T hn dn hn dc)
  exact bgroupSubgroup B U (eq.symm ▸ bgroupExponentSlice_measurable B e)

theorem fixedBorelExponentSlice_laws {W : Type} [AddCommGroup W] [MeasurableSpace W]
    (bw : BorelAddStructure W) (T : W→+W→+FixedAmbient)
    (mT : Measurable (fun p : W×W=>T p.1 p.2))
    {n e : ℕ} (hn : ∀ x : W,n • x=0) (dn : n∣e) (dc : n∣e.choose 2) :
    ClassTwo (fixedBorelExponentSlice bw T mT hn dn dc).carrier ∧
      ExponentDivides e (fixedBorelExponentSlice bw T mT hn dn dc).carrier :=
  ⟨classTwo_of_embedding (BoundedSlice (E:=FixedAmbient) T hn dn).subtype
    Subtype.val_injective PairingGroup.classTwo,boundedSlice_exponent T hn dn hn dc⟩

theorem fixedBorelExponentSlice_lifts {G W : Type} [Group G] [AddCommGroup W] [MeasurableSpace W]
    (bw : BorelAddStructure W) (T : W→+W→+FixedAmbient)
    (mT : Measurable (fun p : W×W=>T p.1 p.2))
    {n e : ℕ} (hn : ∀ x : W,n • x=0) (dn : n∣e) (dc : n∣e.choose 2)
    (f : G→*PairingGroup (passiveTensor (E:=FixedAmbient) T)) (hf : Injective f) (he : ExponentDivides e G) :
    ∃ f : G→*(fixedBorelExponentSlice bw T mT hn dn dc).carrier,Injective f := by
  let U := BoundedSlice (E:=FixedAmbient) T hn dn
  have m (x : G) : f x∈U := (boundedSlice_iff T hn dn hn dc (f x)).2 (by rw [←map_pow,he x,map_one])
  exact ⟨f.codRestrict U m,fun _ _ h=>hf (congrArg Subtype.val h)⟩

theorem fixedBorel_derived_group_of_rectangle {K W : Type} [AddCommGroup W] [MeasurableSpace W]
    (hk : ℵ₀≤#K) (hkc : #K≤Cardinal.continuum) (bw : BorelAddStructure W)
    (T : W→+W→+FixedAmbient) (mT : Measurable (fun p : W×W=>T p.1 p.2)) (hT : RectExact K W T)
    (n : ℕ) (hn : 2≤n) :
    ∃ B : BorelGroupHost.{0},ClassTwo B.carrier ∧ ExponentDivides n (commutator B.carrier) ∧
      ∀ (G : Type) [Group G],ClassTwo G→ExponentDivides n (commutator G)→#G≤#K→
         ∃ f : G→*B.carrier,Injective f := by
  obtain ⟨U,mU,h⟩ := fixedBorel_bounded_pairing_of_rectangle hk hkc T mT hT n (by omega)
  have hU (x : killedBy W n) : n • x=0 := Subtype.ext (mem_killedBy.1 x.property)
  let bU := bw.killedBy n
  let B : BorelGroupHost.{0} := fixedBorelPairing bU U mU
  refine ⟨B,fixedBorelPairing_classTwo bU U mU,?_,h⟩
  change ExponentDivides n (commutator (PairingGroup (passiveTensor (E:=FixedAmbient) U)))
  exact passivePairing_derived_killed U hU

theorem fixedBorel_exponent_group_of_rectangle {K W : Type} [AddCommGroup W] [MeasurableSpace W]
    (hk : ℵ₀≤#K) (hkc : #K≤Cardinal.continuum) (bw : BorelAddStructure W)
    (T : W→+W→+FixedAmbient) (mT : Measurable (fun p : W×W=>T p.1 p.2)) (hT : RectExact K W T)
    (e : ℕ) (he : 3≤e) :
    ∃ B : BorelGroupHost.{0},ClassTwo B.carrier ∧ ExponentDivides e B.carrier ∧
      ∀ (G : Type) [Group G],ClassTwo G→ExponentDivides e G→#G≤#K→
         ∃ f : G→*B.carrier,Injective f := by
  let n := Nat.gcd e (e.choose 2)
  have hn : 0<n := Nat.gcd_pos_of_pos_left _ (by omega)
  have dn : n∣e := Nat.gcd_dvd_left _ _
  have dc : n∣e.choose 2 := Nat.gcd_dvd_right _ _
  obtain ⟨U,mU,h⟩ := fixedBorel_bounded_pairing_of_rectangle hk hkc T mT hT n hn
  have hU (x : killedBy W n) : n • x=0 := Subtype.ext (mem_killedBy.1 x.property)
  let bU := bw.killedBy n
  let B := fixedBorelExponentSlice bU U mU hU dn dc
  obtain ⟨hClass,hExp⟩ := fixedBorelExponentSlice_laws bU U mU hU dn dc
  refine ⟨B,hClass,hExp,?_⟩
  intro G _ hg heG hs
  obtain ⟨f,hf⟩ := h G hg (derived_exponent_of_group_exponent hg heG) hs
  exact fixedBorelExponentSlice_lifts bU U mU hU dn dc f hf heG

theorem fixedBorel_derived_group_upper {K : Type} (hk : ℵ₀≤#K) (hkc : #K≤Cardinal.continuum)
    (hK : Kunen K) (n : ℕ) (hn : 2≤n) :
    ∃ B : BorelGroupHost.{0},ClassTwo B.carrier ∧ ExponentDivides n (commutator B.carrier) ∧
      ∀ (G : Type) [Group G],ClassTwo G→ExponentDivides n (commutator G)→#G≤#K→
         ∃ f : G→*B.carrier,Injective f := by
  obtain ⟨T,mT,hT⟩ := fixed_borel_integral_rectangle (K:=K) hk hkc hK
  exact fixedBorel_derived_group_of_rectangle (W:=TensorInput 1) hk hkc (baddTensorInput 1) T mT hT n hn

theorem fixedBorel_exponent_group_upper {K : Type} (hk : ℵ₀≤#K) (hkc : #K≤Cardinal.continuum)
    (hK : Kunen K) (e : ℕ) (he : 3≤e) :
    ∃ B : BorelGroupHost.{0},ClassTwo B.carrier ∧ ExponentDivides e B.carrier ∧
      ∀ (G : Type) [Group G],ClassTwo G→ExponentDivides e G→#G≤#K→
         ∃ f : G→*B.carrier,Injective f := by
  obtain ⟨T,mT,hT⟩ := fixed_borel_integral_rectangle (K:=K) hk hkc hK
  exact fixedBorel_exponent_group_of_rectangle (W:=TensorInput 1) hk hkc (baddTensorInput 1) T mT hT e he

#print axioms fixedBorel_derived_group_upper
#print axioms fixedBorel_exponent_group_upper

end
end InvariantsUniversality.BorelTensors
