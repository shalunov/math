import IUPrimeExtensionUniversalRanks
import IUIndependentPairTests

open Set Function Filter MeasureTheory Topology
open scoped Classical Topology
namespace InvariantsUniversality.PrimeExtension

def bitShift (z x : Cantor) : Cantor := fun i=>if z i then !x i else x i

@[simp] theorem bitShift_zero (x : Cantor) : bitShift (fun _=>false) x = x := by
  funext i
  rfl

@[simp] theorem bitShift_self (x : Cantor) : bitShift x x = (fun _=>false) := by
  funext i
  cases hx : x i <;> simp [bitShift,hx]

theorem bitShift_assoc (z t x : Cantor) :
    bitShift (bitShift z t) x = bitShift z (bitShift t x) := by
  funext i
  cases h₁ : z i <;> cases h₂ : t i <;> cases h₃ : x i <;> simp [bitShift,h₁,h₂,h₃]

theorem bitShift_comm (x y : Cantor) : bitShift x y = bitShift y x := by
  funext i
  cases h₁ : x i <;> cases h₂ : y i <;> simp [bitShift,h₁,h₂]

@[simp] theorem bitShift_twice (t x : Cantor) : bitShift t (bitShift t x) = x := by
  rw [← bitShift_assoc,bitShift_self,bitShift_zero]

theorem continuous_bitShift : Continuous (fun p : Cantor×Cantor=>bitShift p.1 p.2) := by
  apply continuous_pi
  intro i
  change Continuous ((fun p : Bool×Bool=> if p.1 then !p.2 else p.2) ∘
    fun p : Cantor×Cantor => (p.1 i,p.2 i))
  exact continuous_of_discreteTopology.comp
    (((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd))

theorem continuous_fixed_bitShift (t : Cantor) : Continuous (bitShift t) :=
  continuous_bitShift.comp (continuous_const.prodMk continuous_id)

def shiftHomeo (t : Cantor) : Cantor ≃ₜ Cantor where
  toEquiv := ⟨bitShift t,bitShift t,bitShift_twice t,bitShift_twice t⟩
  continuous_toFun := continuous_fixed_bitShift t
  continuous_invFun := continuous_fixed_bitShift t

theorem shift_preserving (t : Cantor) :
    MeasurePreserving (bitShift t) JPCube.fairHaar JPCube.fairHaar :=
  ⟨(continuous_fixed_bitShift t).measurable,JPCube.fairHaar_translate t⟩

def maskTape (a z : Cantor) : Cantor := fun i=>a (jpRow i) && z i

theorem continuous_maskTape : Continuous (fun p : Cantor×Cantor=>maskTape p.1 p.2) := by
  apply continuous_pi
  intro i
  change Continuous ((fun p : Bool×Bool => p.1 && p.2) ∘
    fun p : Cantor×Cantor => (p.1 (jpRow i),p.2 i))
  exact continuous_of_discreteTopology.comp
    (((continuous_apply _).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd))

def shiftResampling (a : Cantor) (z x : Cantor) : Cantor := bitShift (maskTape a z) x

theorem continuous_shiftResampling :
    Continuous (fun p : Cantor×(Cantor×Cantor)=>shiftResampling p.1 p.2.1 p.2.2) :=
  continuous_bitShift.comp ((continuous_maskTape.comp
    (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)

theorem continuous_fixed_shiftResampling (a : Cantor) :
    Continuous (fun p : Cantor×Cantor=>shiftResampling a p.1 p.2) :=
  continuous_shiftResampling.comp (continuous_const.prodMk continuous_id)

theorem shiftResampling_twice (a z x : Cantor) :
    shiftResampling a z (shiftResampling a z x) = x :=
  bitShift_twice (maskTape a z) x

def resampleShear (a : Cantor) : Cantor×Cantor ≃ₜ Cantor×Cantor where
  toEquiv := ⟨fun p=>(p.1,shiftResampling a p.1 p.2),
    fun p=>(p.1,shiftResampling a p.1 p.2),
    fun p=>Prod.ext rfl (shiftResampling_twice a p.1 p.2),
    fun p=>Prod.ext rfl (shiftResampling_twice a p.1 p.2)⟩
  continuous_toFun := continuous_fst.prodMk (continuous_fixed_shiftResampling a)
  continuous_invFun := continuous_fst.prodMk (continuous_fixed_shiftResampling a)

def rawRowSplice (a y x : Cantor) : Cantor := fun i=>if a (jpRow i) then y i else x i

theorem rawRowSplice_shear (a y x : Cantor) :
    shiftResampling a (bitShift x y) x = rawRowSplice a y x := by
  funext i
  cases hA : a (jpRow i) <;> cases hX : x i <;> cases hY : y i <;>
    simp [shiftResampling,maskTape,bitShift,rawRowSplice,hA,hX,hY]

def rawShear : Cantor×Cantor ≃ₜ Cantor×Cantor where
  toEquiv := ⟨fun p=>(bitShift p.2 p.1,p.2),fun p=>(bitShift p.2 p.1,p.2),
    fun p=>Prod.ext (bitShift_twice p.2 p.1) rfl,fun p=>Prod.ext (bitShift_twice p.2 p.1) rfl⟩
  continuous_toFun := (continuous_bitShift.comp (continuous_snd.prodMk continuous_fst)).prodMk
     continuous_snd
  continuous_invFun := (continuous_bitShift.comp (continuous_snd.prodMk continuous_fst)).prodMk
     continuous_snd

abbrev CantorPair := Cantor×Cantor
noncomputable abbrev fairPair : Measure CantorPair := JPCube.fairHaar.prod JPCube.fairHaar

theorem rowShift_forall_iff_eventually {P : Cantor→Prop} {l : Filter Cantor} [l.NeBot]
    (inv : ∀ z,Tendsto (bitShift z) l l)
    (subsetShift : ∀ x y,P x → P y → P (bitShift x y)) :
    (∀ᶠ x in l,P x) ↔ ∀ x,P x := by
  constructor
  · intro h t
    obtain ⟨x,hx,htx⟩ := (h.and ((inv t).eventually h)).exists
    have v := subsetShift (bitShift t x) x htx hx
    rwa [bitShift_assoc,bitShift_self,bitShift_comm t _,bitShift_zero] at v
  · exact Eventually.of_forall

def goodShift {Y : Type*} (l : Filter Cantor) (f : Cantor→Y) (F : Y→Y→Prop) (t : Cantor) : Prop :=
  ∀ᶠ x in l,F (f x) (f (bitShift t x))

theorem goodShift_xor {Y : Type*} {l : Filter Cantor} (inv : ∀ z,Tendsto (bitShift z) l l)
    {f : Cantor→Y} {F : Y→Y→Prop} (hF : (∀ ⦃x y z⦄,F x y → F y z → F x z)) {s t : Cantor}
    (hs : goodShift l f F s) (ht : goodShift l f F t) :
    goodShift l f F (bitShift s t) := by
  filter_upwards [ht,(inv t).eventually hs] with x hx hy
  rw [bitShift_assoc]
  exact hF hx hy

theorem goodShift_masks_all {Y : Type*} {l : Filter Cantor} [l.NeBot]
    (inv : ∀ z,Tendsto (bitShift z) l l) {f : Cantor→Y} {F : Y→Y→Prop} (hf : (∀ ⦃x y z⦄,F x y → F y z → F x z))
    (a : Cantor) :
    (∀ᶠ z in l,goodShift l f F (maskTape a z)) ↔ ∀ z,goodShift l f F (maskTape a z) := by
  apply rowShift_forall_iff_eventually inv
  intro x y hx hy
  have eq : maskTape a (bitShift x y) = bitShift (maskTape a x) (maskTape a y) := by
    funext i
    cases ha : a (jpRow i) <;> simp [maskTape,bitShift,ha]
  rw [eq]
  exact goodShift_xor inv hf hx hy

open MeasureTheory in
theorem shift_tendsto_ae (z : Cantor) :
    Tendsto (bitShift z) (ae JPCube.fairHaar) (ae JPCube.fairHaar) :=
  (shift_preserving z).quasiMeasurePreserving.tendsto_ae

theorem shift_tendsto_residual (z : Cantor) :
    Tendsto (bitShift z) (residual Cantor) (residual Cantor) :=
  tendsto_residual_of_isOpenMap (shiftHomeo z).continuous (shiftHomeo z).isOpenMap

noncomputable def residualOrHaar (cat : Bool) : Filter Cantor :=
  if cat then residual Cantor else ae JPCube.fairHaar

theorem translation_typical_filter (cat : Bool) (z : Cantor) :
    Tendsto (bitShift z) (residualOrHaar cat) (residualOrHaar cat) := by
  cases cat
  · exact shift_tendsto_ae z
  · exact shift_tendsto_residual z

end InvariantsUniversality.PrimeExtension
