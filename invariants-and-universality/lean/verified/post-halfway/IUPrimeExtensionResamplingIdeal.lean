import IUPrimeExtensionRawResampling

open Set Function Filter MeasureTheory
open scoped Classical Topology
namespace InvariantsUniversality.PrimeExtension

def shiftIdeal {Y : Type*} (l : Filter Cantor) (inv : ∀ t,Tendsto (bitShift t) l l)
    (f : Cantor→Y) (F : Y→Y→Prop) (hF : Equivalence F) : BitIdeal ℕ where
  sets := {a | ∀ z,goodShift l f F (maskTape (boolCode a) z)}
  empty_mem := by
    intro z
    have eq : maskTape (boolCode (∅ : Set ℕ)) z = (fun _=>false) := by
      funext i; simp [maskTape,boolCode]
    rw [eq]
    exact Eventually.of_forall (fun x => by rw [bitShift_zero]; exact hF.refl _)
  mono_mem := by
    intro s t h ht z
    have eq : maskTape (boolCode t) (maskTape (boolCode s) z) =
        maskTape (boolCode s) z := by
      funext i
      by_cases hs : jpRow i ∈ s
      · have hb := h hs
        simp [maskTape,boolCode,hs,hb]
      · simp [maskTape,boolCode,hs]
    have g := ht (maskTape (boolCode s) z)
    rwa [eq] at g
  union_mem := by
    intro s t hs ht z
    let p : Cantor := fun i=>if jpRow i∈s then false else z i
    have eq : maskTape (boolCode (s∪t)) z =
        bitShift (maskTape (boolCode s) z) (maskTape (boolCode t) p) := by
      funext i
      by_cases h : jpRow i∈s <;> by_cases k : jpRow i∈t <;> cases d:z i <;>
        simp [boolCode,maskTape,bitShift,p,h,k,d]
    change goodShift l f F (maskTape (boolCode (s∪t)) z)
    rw [eq]
    exact goodShift_xor (F:=F) inv (fun {_ _ _} hs ht=>hF.trans hs ht) (hs z) (ht p)

theorem outer_le_shiftIdeal {Y : Type*} {l : Filter Cantor}
    {inv : ∀ t,Tendsto (bitShift t) l l}
    {f : Cantor→Y} {F : Y→Y→Prop} {hF : Equivalence F} {I J : BitIdeal ℕ}
    (hhom : ∀ x y,(primeCompose I J).Rel x y → F (f x) (f y)) :
    I.sets ⊆ (shiftIdeal l inv f F hF).sets := by
  intro s hs z
  apply Eventually.of_forall
  intro x
  apply hhom
  exact primeCompose_rows_preserve hs fun i hi => by
    simp [bitShift,maskTape,boolCode,hi]

theorem finite_bit_differences_preserve {I J : BitIdeal ℕ} (hJ : J.ContainsFinite)
    {x y : Cantor} (h : (bitsDiff x y).Finite) : (primeCompose I J).Rel x y := by
  apply primeCompose_finite_per_row_preserves hJ
  intro n
  exact (h.image (fun i=> (jpColumn i).2)).subset (by
    rintro m ⟨k,hk⟩
    exact ⟨tripleIndex n m k,hk,by simp⟩)

def resampleRead {Y : Type*} (f : Cantor→Y) (a : Cantor) (p : CantorPair) : Y×Y :=
  (f p.2,f (shiftResampling a p.1 p.2))

def resampleEvent {Y : Type*} (f : Cantor→Y) (B : Set (Y×Y)) (a : Cantor) : Set CantorPair :=
  resampleRead f a ⁻¹' B

theorem resampleEvent_borel {Y : Type*} [MeasurableSpace Y] {f : Cantor→Y}
    (hf : Measurable f) {B : Set (Y×Y)} (hB : MeasurableSet B) (a : Cantor) :
    MeasurableSet (resampleEvent f B a) :=
  (hf.comp measurable_snd |>.prodMk
    (hf.comp (continuous_fixed_shiftResampling a).measurable)) hB

theorem resampleRead_rewrite_raw {Y : Type*} (f : Cantor→Y) (a : Cantor) (p : CantorPair) :
    resampleRead f a (rawShear p) = (f p.2,f (rawRowSplice a p.1 p.2)) := by
  change (f p.2,f (shiftResampling a (bitShift p.2 p.1) p.2)) =
    (f p.2,f (rawRowSplice a p.1 p.2))
  rw [rawRowSplice_shear]

theorem support_then_mask (a : Cantor) : boolCode (bitsSupport a) = a := by
  funext i
  cases h:a i <;> simp [boolCode,bitsSupport,h]

theorem no_proper_extension_means_all_shifts {Y : Type*} {l : Filter Cantor}
    {inv : ∀ t,Tendsto (bitShift t) l l}
    {F : Y→Y→Prop} {f : Cantor→Y} {hF : Equivalence F} {I J : BitIdeal ℕ} {a : Ordinal.{0}}
    (hI : ∀ T : BitIdeal ℕ,T.Proper → I.sets ⊆ T.sets → ¬ PrimePi a T.codes)
    (hhom : ∀ x y,(primeCompose I J).Rel x y → F (f x) (f y))
    (hr : PrimePi a (shiftIdeal l inv f F hF).codes) :
    ∀ t,goodShift l f F t := by
  have improper : Set.univ ∈ (shiftIdeal l inv f F hF).sets := by
    by_contra h
    exact (hI _ h (outer_le_shiftIdeal hhom)) hr
  intro t
  have eq : maskTape (boolCode (Set.univ : Set ℕ)) t = t := by
    funext i; simp [maskTape,boolCode]
  have h := improper t
  rwa [eq] at h

end InvariantsUniversality.PrimeExtension
