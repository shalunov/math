module
public import IUPrintedBorelTensorPairingStock
public import JointGroupsUnrestrictedGroupLowerExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical Cardinal commutatorElement
open Set Function Cardinal InvariantsUniversality.KunenBorel
open IU.Root.Ch17.JointGroups IU.Root.Packing
noncomputable section
universe u v w

/-- A single Borel comparison on arbitrary standard Borel spaces
pulls back to the rectangle sigma algebra under separate labels. -/
theorem bRectPullback {K : Type u} {X : Type v} {Y : Type w} [MeasurableSpace X] [MeasurableSpace Y]
    {D : Set (X×Y)} (mD : MeasurableSet D) (p : K→X) (q : K→Y) :
    @MeasurableSet _ (MeasurableSpace.generateFrom (Rectangles K)) {z : K×K | (p z.1,q z.2)∈D} := by
  let T : MeasurableSpace K := ⊤
  have eq : @Prod.instMeasurableSpace K K T T = MeasurableSpace.generateFrom (Rectangles K) := by
    change @Prod.instMeasurableSpace K K ⊤ ⊤ = _
    exact (@generateFrom_prod K K ⊤ ⊤).symm
  rw [←eq]
  have mp : @Measurable K X T _ p := measurable_from_top
  have mq : @Measurable K Y T _ q := measurable_from_top
  exact ((mp.comp (@measurable_fst K K T T)).prodMk (mq.comp (@measurable_snd K K T T))) mD

theorem bgroupComm_mem_measurable (B : BorelGroupHost.{u}) (q : B.carrier) :
    MeasurableSet {p : B.carrier×B.carrier | ⁅p.1,p.2⁆=q} := by
  have eq : {p : B.carrier×B.carrier | ⁅p.1,p.2⁆=q}
      ={p : B.carrier×B.carrier | p.1*p.2*(p.2*p.1)⁻¹=q} := by
    ext p
    simp only [commutatorElement_def,mul_inv_rev,mul_assoc]
  rw [eq]
  exact bgroupCommTest_measurable B q

/-- The actual colored Heisenberg guest reads the binary table at its
distinguished row and column generators. There is no uniformity
assumption on the Borel host indexed by the guest. -/
theorem weakPaint_kunen_of_Borel {K : Type} (hk : ℵ₀≤#K)
    {m : ℕ} (hm : 2≤m)
    (receive : ∀ T : Array 2 (#K) (Slot (#K)),
      ∃ B : BorelGroupHost.{0},∃ e : WeakPaintGroup m T→*B.carrier,Injective e) :
    Kunen K := by
  intro D
  obtain ⟨p⟩ := Cardinal.eq.mp (Cardinal.mk_ord_toType (#K)).symm
  let _ : Infinite (Slot (#K)) := Cardinal.infinite_iff.2 (hk.trans_eq (Cardinal.mk_ord_toType _).symm)
  obtain ⟨c₀,c₁,diff⟩ := exists_pair_ne (Slot (#K))
  let T : Array 2 (#K) (Slot (#K)) := fun z=>if (p.symm (z 0),p.symm (z 1))∈D then c₁ else c₀
  obtain ⟨B,e,ie⟩ := receive T
  let g (c : Slot (#K)) := e (PairingGroup.centerEmbedding (weakPaintForm m T) (Multiplicative.ofAdd (commutatorPaint m c)))
  have gd : g c₀≠g c₁ := by
    intro h
    have h' := congrArg Multiplicative.toAdd (PairingGroup.centerEmbedding_injective (ie h))
    change commutatorPaint m c₀=commutatorPaint m c₁ at h'
    apply intCyclicOne_nonzero_of_two hm
    simpa only [commutatorPaint,Finsupp.single_eq_same,Finsupp.single_eq_of_ne diff] using
      congrArg (fun f : MarkedColorSpace m (a:=#K)=>f c₀) h'
  let L (x : K) := e (weakPaintRow m T (p x))
  let R (y : K) := e (weakPaintCol m T (p y))
  have read (x y : K) : ⁅L x,R y⁆=g (if (x,y)∈D then c₁ else c₀) := by
    change ⁅e (weakPaintRow m T (p x)),e (weakPaintCol m T (p y))⁆=_
    rw [←map_commutatorElement,weakPaint_commutator]
    change g (T (twoRecord (p x) (p y)))=_
    change g (if (p.symm (p x),p.symm (p y))∈D then c₁ else c₀)=_
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  have eq : D={z : K×K | (L z.1,R z.2)∈{p : B.carrier×B.carrier | ⁅p.1,p.2⁆=g c₁}} := by
    ext z
    change z∈D ↔ ⁅L z.1,R z.2⁆=g c₁
    rw [read]
    rcases z with ⟨x,y⟩
    by_cases h : (x,y)∈D
    · simp [h]
    · simp [h,gd]
  rw [eq]
  exact bRectPullback (bgroupComm_mem_measurable B (g c₁)) L R

theorem fixedBorel_external_exponent_lower {K : Type} (hk : ℵ₀≤#K)
    (e : ℕ) (he : 3≤e)
    (h : ∀ (G : Type) [Group G],ClassTwo G→ExponentDivides e G→#G≤#K→
      ∃ B : BorelGroupHost.{0},∃ f : G→*B.carrier,Injective f) :
    Kunen K := by
  obtain ⟨m,hm,he',hc⟩ := exponent_has_color_order he
  exact weakPaint_kunen_of_Borel hk hm (fun T=>h (WeakPaintGroup m T) PairingGroup.classTwo
    (weakPaint_exponent m T he' hc) (weakPaintGroup_card m T hk))

theorem fixedBorel_external_derived_lower {K : Type} (hk : ℵ₀≤#K)
    (n : ℕ) (hn : 2≤n)
    (h : ∀ (G : Type) [Group G],ClassTwo G→ExponentDivides n (commutator G)→#G≤#K→
      ∃ B : BorelGroupHost.{0},∃ f : G→*B.carrier,Injective f) :
    Kunen K :=
  weakPaint_kunen_of_Borel hk hn (fun T=>h (WeakPaintGroup n T) PairingGroup.classTwo
    (weakPaint_derived_killed n T) (weakPaintGroup_card n T hk))

#print axioms fixedBorel_external_exponent_lower
#print axioms fixedBorel_external_derived_lower

end
end InvariantsUniversality.BorelTensors
