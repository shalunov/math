import IUClosedBankCategoryStock

namespace InvariantsUniversality.MarkedFreeze.ClosedBankErgodicity
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Classical Topology
noncomputable section
universe u v w
variable {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
variable {X : Type v} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X]
variable {Y : Type w} [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
  [BorelSpace Y]

theorem closed_bank_local_window (E : ℕ→Setoid Y)
    (hE : ∀ n,IsClosed {p : Y×Y | E n p.1 p.2})
    {f : X→Y} (mf : Measurable f) (hOrbit : ∀ (g : G) (x : X),∃ n,E n (f x) (f (g • x)))
    {O : Set X} (oO : IsOpen O) (nO : O.Nonempty) :
    ∃ (V : Set X) (W : Set G) (C : Set X) (n : ℕ),
      IsOpen V ∧ V.Nonempty ∧ V⊆O ∧ IsOpen W ∧ 1∈W ∧ C∈residual X ∧ ContinuousOn f C ∧
      ∀ (x : X) (g : G),x∈V→g∈W→x∈C→g • x∈C→E n (f x) (f (g • x)) := by
  obtain ⟨C,rC,cC⟩ := measurable_continuousOn_residual mf
  let b : G×X→X := fun p=>p.1 • p.2
  have cb : Continuous b := continuous_smul
  let A (n : ℕ) : Set (G×X) := {p | E n (f p.2) (f (b p))}
  have mA (n : ℕ) : MeasurableSet (A n) :=
    (hE n).measurableSet.preimage
      ((mf.comp measurable_snd).prodMk (mf.comp cb.measurable))
  have nBO : (b ⁻¹' O).Nonempty := by
    obtain ⟨x,hx⟩ := nO
    exact ⟨(1,x),by simpa only [b,mem_preimage,one_smul] using hx⟩
  obtain ⟨n,L,U,oL,oU,nL,nU,hsub,hEv⟩ := find_residual_rectangle A mA
    (oO.preimage cb) nBO (fun p _=>let ⟨i,hi⟩:=hOrbit p.1 p.2; mem_iUnion.mpr ⟨i,hi⟩)
  let D : Set (G×X) := Prod.snd ⁻¹' C ∩ b ⁻¹' C
  have rD : D∈residual (G×X) :=
    inter_mem ((tendsto_residual_of_isOpenMap continuous_snd isOpenMap_snd).eventually rC)
      ((tendsto_residual_of_isOpenMap cb isOpenMap_leftAction).eventually rC)
  let R := L ×ˢ U ∩ D
  have cV : Continuous (fun p : R=>(f p.val.2,f (b p.val))) := by
    apply Continuous.prodMk
    · exact cC.comp_continuous (continuous_snd.comp continuous_subtype_val) (fun p=>p.property.2.1)
    · exact cC.comp_continuous (cb.comp continuous_subtype_val) (fun p=>p.property.2.2)
  let S : Set R := (fun p : R=>(f p.val.2,f (b p.val))) ⁻¹' {p | E n p.1 p.2}
  have cS : IsClosed S := (hE n).preimage cV
  have dS : Dense S := by
    apply dense_iff_inter_open.mpr
    intro J hJ hN
    obtain ⟨K,oK,hK⟩ := isOpen_induced_iff.mp hJ
    obtain ⟨p,hp⟩ := hN
    have hpK : p.val∈K := by
      change p∈Subtype.val ⁻¹' K
      rwa [hK]
    have nK : (K∩L×ˢU).Nonempty := ⟨p.val,hpK,p.property.1⟩
    obtain ⟨q,hq,hqD,hqA⟩ := (dense_of_mem_residual (inter_mem rD hEv)).inter_open_nonempty
      (K∩L×ˢU) (oK.inter (oL.prod oU)) nK
    have hq' : (⟨q,hq.2,hqD⟩ : R)∈J := by
      rw [←hK]
      exact hq.1
    exact ⟨⟨q,hq.2,hqD⟩,hq',hqA hq.2⟩
  have hAll (g : G) (x : X) (hg : g∈L) (hx : x∈U) (hxC : x∈C) (hC' : g • x∈C) :
      E n (f x) (f (g • x)) := by
    have hi : (⟨(g,x),⟨hg,hx⟩,⟨hxC,hC'⟩⟩ : R)∈S := by
      rw [←cS.closure_eq,dS.closure_eq]
      trivial
    exact hi
  obtain ⟨k,hk⟩ := nL
  let V : Set X := (fun y : X=>k⁻¹ • y) ⁻¹' U
  let W : Set G := (fun g : G=>g*k) ⁻¹' L
  let C' : Set X := C∩(fun y : X=>k⁻¹ • y) ⁻¹' C
  have oV : IsOpen V := oU.preimage (continuous_const.smul continuous_id)
  have hVO : V⊆O := fun y hy=>by
    have h := hsub (show (k,k⁻¹ • y)∈L×ˢU from ⟨hk,hy⟩)
    simpa only [mem_preimage,b,smul_inv_smul] using h
  have rC' : C'∈residual X := by
    let kI : X ≃ₜ X := Homeomorph.smul k⁻¹
    exact inter_mem rC ((tendsto_residual_of_isOpenMap kI.continuous kI.isOpenMap).eventually rC)
  refine ⟨V,W,C',n,oV,?_,hVO,oL.preimage (continuous_id.mul continuous_const),
    by simpa only [W,mem_preimage,one_mul] using hk,rC',cC.mono inter_subset_left,?_⟩
  · obtain ⟨x,hx⟩ := nU
    exact ⟨k • x,by simpa only [V,mem_preimage,inv_smul_smul] using hx⟩
  · intro x g hx hg hxc hgxc
    have a₁ := hAll k (k⁻¹ • x) hk hx hxc.2 (by simpa only [smul_inv_smul] using hxc.1)
    have a₂ := hAll (g*k) (k⁻¹ • x) hg hx hxc.2
      (by simpa only [mul_smul,smul_inv_smul] using hgxc.1)
    rw [smul_inv_smul] at a₁
    rw [mul_smul,smul_inv_smul] at a₂
    exact (E n).trans ((E n).symm a₁) a₂

end
end InvariantsUniversality.MarkedFreeze.ClosedBankErgodicity

#print axioms InvariantsUniversality.MarkedFreeze.ClosedBankErgodicity.closed_bank_local_window
