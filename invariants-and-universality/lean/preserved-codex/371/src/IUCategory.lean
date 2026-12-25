import IUShaniFilter
import TauKU
import IUBorelCategoryStock

open Set Function Filter Topology TopologicalSpace
namespace InvariantsUniversality.ShaniFilter

abbrev Raw (n : ℕ) := P n × Mat × Mat
abbrev Low (n : ℕ) := {z : P n × Mat // Valid n z.1 z.2}

def forget {n : ℕ} (x : X n) : Low n := ⟨(x.val.1,x.val.2.1),x.property.1⟩

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

lemma takeGeneric [BaireSpace A] [Nonempty A] {p : A → Prop} (h : ∀ᵇ x, p x) :
    ∃ x, p x := (dense_of_mem_residual h).nonempty

lemma upGeneric {s : Set A} (hs : s ∈ residual A) {p : s → Prop} (h : ∀ᵇ x, p x) :
    ∀ᵇ x : A, ∃ v : x ∈ s, p ⟨x,v⟩ := by
  have hm : IsMeagre {x : s | p x}ᶜ := by rwa [IsMeagre, compl_compl]
  filter_upwards [hs,hm.image_val] with x hx ha
  exact ⟨hx,Classical.byContradiction fun hn => ha ⟨⟨x,hx⟩,hn,rfl⟩⟩

lemma downGeneric {f : A → B} (hi : IsInducing f) (hd : DenseRange f) :
    Tendsto f (residual A) (residual B) := by
  apply le_countableGenerate_iff_of_countableInterFilter.mpr
  rintro t ⟨ho,ht⟩
  apply residual_of_dense_open (ho.preimage hi.continuous)
  rw [hi.dense_iff, image_preimage_eq_inter_range]
  exact fun x => ht.inter_of_isOpen_left hd ho (f x)

lemma pull (f : A ≃ₜ B) : Tendsto f (residual A) (residual B) :=
  tendsto_residual_of_isOpenMap f.continuous f.isOpenMap

variable {n : ℕ}
local instance : BorelSpace (P n) := Pi.borelSpace (X := fun _ : Fin n => Mat)
local instance : BorelSpace (P n × Mat) := Prod.borelSpace
local instance : BorelSpace (Raw n) := Prod.borelSpace

lemma witness {p : X n → Prop} (h : ∀ᵇ x, p x) :
    ∃ G : Set (Raw n), MeasurableSet G ∧ G ∈ residual (Raw n) ∧
      ∀ z ∈ G, ∃ v, p ⟨z,v⟩ ∧ Injective (lower n z.1 z.2.1) := by
  have hp := upGeneric generic_X h
  have hd := (pull (Homeomorph.prodAssoc (P n) Mat Mat).symm).eventually
    ((tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst).eventually generic_lower)
  obtain ⟨G,hG,hdG,hsub⟩ := eventually_residual.mp (hp.and hd)
  refine ⟨G,hG.measurableSet,residual_of_dense_Gδ hG hdG,?_⟩
  intro z hz
  obtain ⟨⟨v,hv⟩,_,d'⟩ := hsub z hz
  exact ⟨v,hv,d'⟩

open InvariantsUniversality.BorelCategory

/-- The predicate being witnessed need have no regularity. -/
lemma fixColumn {Q : P n → Mat → Mat → Prop}
    (h : ∀ᵇ z : Raw n, Q z.1 z.2.1 z.2.2) :
    ∃ c : Mat, ∃ D : Set (P n), MeasurableSet D ∧ D ∈ residual (P n) ∧
      (∀ p ∈ D, ∀ᵇ b, Q p b c) ∧ ∀ᵇ z : P n × Mat, Q z.1 z.2 c := by
  obtain ⟨G,hG,hd,hsub⟩ := eventually_residual.mp h
  have h1 := (pull (Homeomorph.prodAssoc (P n) Mat Mat))
    (residual_of_dense_Gδ hG hd)
  obtain ⟨c,hc⟩ := takeGeneric (TauCeti.eventually_eventually_right_of_mem_residual h1)
  let W := {z : P n × Mat | (z.1,z.2,c) ∈ G}
  have hw : MeasurableSet W := hG.measurableSet.preimage
    (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  let D := {p : P n | ∀ᵇ b : Mat, (p,b) ∈ W}
  refine ⟨c,D,?_,TauCeti.curry_le_residual (show W ∈ residual _ from hc),?_,?_⟩
  · have e : D = (largeParameters Wᶜ univ)ᶜ := by
      ext p
      simp [D,largeParameters,Section,IsMeagre,Filter.Eventually]
      rfl
    exact e ▸ (measurableSet_largeParameters hw.compl isOpen_univ).compl
  · exact fun p hp => Eventually.mono hp fun b hb => hsub (p,b,c) hb
  · exact hc.mono fun z hz => hsub (z.1,z.2,c) hz

end InvariantsUniversality.ShaniFilter
