import PFJ.Extract
import PFJ.Bridge
import PFJ.TuringLocalization

/-!
# Removing the private addresses from common lower bounds

Keep the whole label field as part of the parameter. Split a single
address off the independent tuple. The opposite face, the overlap and
the remaining address join have Borel real representatives depending
only on the parameter with that coordinate deleted. The fair tape
removal theorem therefore applies to the two observations jointly.
-/

noncomputable section
open MeasureTheory Function Set
open scoped Classical
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.Chapter8.DegreeObstructions
open IUA41
open Martin.Computability

namespace PFJ

namespace Removal

abbrev Sample (Ω : Type*) (m : ℕ) := Ω × (Fin m → Cantor)

variable {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}

/-- Split address i off the end of the product, retaining the field. -/
private def peel (i : Fin (n+1)) (t : Sample Ω (n+1)) : Sample Ω n × Cantor :=
  ((t.1, fun j => t.2 (i.succAbove j)), t.2 i)

private theorem peel_preserves (ν : Measure Ω) [IsProbabilityMeasure ν] (i : Fin (n+1)) :
    MeasurePreserving (peel i) (joint ν (n+1)) ((joint ν n).prod Martin.fairCoin) := by
  let μ := Martin.fairCoin
  let νn := Measure.pi (fun _ : Fin n => μ)
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i
  have h' := Measure.measurePreserving_swap.comp h
  exact (measurePreserving_prodAssoc ν νn μ).symm.comp ((MeasurePreserving.id ν).prod h')

/-- Put an arbitrary fixed address into the deleted position. -/
private def pad (i : Fin (n+1)) (s : Sample Ω n) : Sample Ω (n+1) :=
  (s.1, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Cantor) i).symm (default,s.2))

private theorem pad_measurable (i : Fin (n+1)) :
    Measurable (pad (Ω := Ω) i) :=
  measurable_fst.prodMk ((MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (n+1) => Cantor) i).symm.measurable.comp
      (measurable_const.prodMk measurable_snd))

omit [MeasurableSpace Ω] in
private theorem pad_peel (i : Fin (n+1)) (t : Sample Ω (n+1)) {j : Fin (n+1)}
    (hj : j ≠ i) : (pad i (peel i t).1).2 j = t.2 j := by
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
  simp [pad, peel]

omit [MeasurableSpace Ω] in
private theorem padded_image (i : Fin (n+1)) (t : Sample Ω (n+1)) (f : Cantor → Cantor)
    {L : Finset (Fin (n+1))} (hi : i ∉ L) :
    L.image (f ∘ (pad i (peel i t).1).2) = L.image (f ∘ t.2) := by
  apply Finset.image_congr
  intro j hj
  exact congrArg f (pad_peel i t (fun he => hi (he ▸ hj)))

private theorem nested (a : Degree) (U V : Finset Cantor) :
    face (face a U) V = dj (face a U) (face a V) := by
  apply below_ext
  intro c
  simp only [dj_below, face_below]
  exact ⟨fun h => ⟨h.1, h.1.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

private theorem insert_addr (a : Degree) (V : Finset Cantor) (r : Cantor) :
    face a (insert r V) = dj (face a V) (actualDegree r) := by
  apply below_ext
  intro c
  simp only [dj_below, face_below, Finset.forall_mem_insert]
  exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩

theorem common_to_degree {u v z : Cantor}
    (h : ∀ r, Reduces r u → Reduces r v → Reduces r z) :
    ∀ d, d ≼ actualDegree u → d ≼ actualDegree v → d ≼ actualDegree z := by
  intro d
  obtain ⟨r, rfl⟩ := actualDegree_surjective d
  simpa only [below_real, kh_reduce] using h r

variable (ν : Measure Ω) [IsProbabilityMeasure ν] (X : Ω → Cantor → Cantor)
    (hX : Measurable (uncurry X))

include hX in
private theorem removeOne (a b : Degree) (C V L : Finset (Fin m)) (i : Fin m)
    (hic : i ∉ C) (hiv : i ∉ V) (hil : i ∉ L) :
    ∀ᵐ t ∂joint ν m, ∀ d, d ≼ face b (V.image (X t.1 ∘ t.2)) →
      d ≼ face (face a (C.image (X t.1 ∘ t.2))) ((insert i L).image t.2) →
      d ≼ face (face a (C.image (X t.1 ∘ t.2))) (L.image t.2) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    let Y : Sample Ω n → Fin (n+1) → Cantor := fun s => X s.1 ∘ (pad i s).2
    have hY : Measurable Y := Measurable.of_eval fun j =>
      hX.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp (pad_measurable i).snd))
    obtain ⟨W, hmW, hW⟩ := measurable_face_rep hY b V
    obtain ⟨U, hmU, hU⟩ := measurable_face_rep hY a C
    obtain ⟨R, hmR, hR⟩ := measurable_face_rep (Ω := Sample Ω n) (pad_measurable i).snd a L
    let Z : Sample Ω n → Cantor := fun s => pair (U s) (R s)
    have hmZ : Measurable Z :=
      (cont_pair continuous_fst continuous_snd).measurable.comp (hmU.prodMk hmR)
    have ha := TuringLocalization.remove_address_prod (P := joint ν n) hmZ hmW
    filter_upwards [(peel_preserves ν i).quasiMeasurePreserving.ae ha] with t ht
    have hw : actualDegree (W (peel i t).1) = face b (V.image (X t.1 ∘ t.2)) :=
      (hW _).trans (congrArg (face b) (padded_image i t (X t.1) hiv))
    have hu : actualDegree (U (peel i t).1) = face a (C.image (X t.1 ∘ t.2)) :=
      (hU _).trans (congrArg (face a) (padded_image i t (X t.1) hic))
    have hr : actualDegree (R (peel i t).1) = face a (L.image t.2) :=
      (hR _).trans (congrArg (face a) (padded_image i t id hil))
    have hz : actualDegree (Z (peel i t).1) =
        face (face a (C.image (X t.1 ∘ t.2))) (L.image t.2) := by
      rw [nested, ← hu, ← hr, dj_real]
    have hh := common_to_degree ht
    rw [kh_pair, ← dj_real, hz, hw] at hh
    rw [Finset.image_insert, insert_addr]
    exact fun d hd hd' => hh d hd' hd

include hX in
private theorem removeExtra (a b : Degree) (C V Q L : Finset (Fin m)) (hc : C ⊆ V)
    (hq : Q ⊆ V) (hl : Disjoint L V) :
    ∀ᵐ t ∂joint ν m, ∀ d, d ≼ face b (V.image (X t.1 ∘ t.2)) →
      d ≼ face (face a (C.image (X t.1 ∘ t.2))) ((L ∪ Q).image t.2) →
      d ≼ face (face a (C.image (X t.1 ∘ t.2))) (Q.image t.2) := by
  induction L using Finset.induction_on with
  | empty =>
    rw [Finset.empty_union]
    exact Filter.Eventually.of_forall fun _ _ _ h => h
  | @insert i L hil ih =>
    have hi : i ∉ V := Finset.disjoint_left.mp hl (Finset.mem_insert_self _ _)
    have hL : Disjoint L V := hl.mono_left (Finset.subset_insert _ _)
    have hiq : i ∉ L ∪ Q := fun h =>
      (Finset.mem_union.mp h).elim hil (fun h' => hi (hq h'))
    rw [Finset.insert_union]
    filter_upwards [removeOne ν X hX a b C V (L ∪ Q) i (fun h => hi (hc h)) hi hiq,
      ih hL] with t ht ht'
    exact fun d hd hd' => ht' d hd (ht d hd hd')

end Removal

section

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (X : Ω → Cantor → Cantor) (hX : Measurable (uncurry X)) {m : ℕ}
    (S T : Finset (Fin m)) {a b : Degree}

include hX in
/-- The upper face on T does not use addresses outside T. Remove these
from the enlarged overlap, one independent address at a time. -/
theorem remove_outside (_hab : a ≼ b) :
    ∀ᵐ t ∂joint ν m, ∀ d, d ≼ face b (T.image (X t.1 ∘ t.2)) →
      d ≼ face (face a ((S ∩ T).image (X t.1 ∘ t.2))) (Finset.univ.image t.2) →
      d ≼ face (face a ((S ∩ T).image (X t.1 ∘ t.2))) (T.image t.2) := by
  have h := Removal.removeExtra ν X hX a b (S ∩ T) T T (Finset.univ \ T)
    Finset.inter_subset_right (Finset.Subset.refl T) Finset.sdiff_disjoint
  rwa [Finset.sdiff_union_of_subset (Finset.subset_univ T)] at h

include hX in
/-- Against the S observation, remove the T-only addresses. Addresses
on the overlap are already computed by their own individual branches. -/
theorem remove_inside (a : Degree) (hx : ∀ w z, actualDegree z ≼ actualDegree (X w z)) :
    ∀ᵐ t ∂joint ν m, ∀ d, d ≼ face a (S.image (X t.1 ∘ t.2)) →
      d ≼ face (face a ((S ∩ T).image (X t.1 ∘ t.2))) (T.image t.2) →
      d ≼ face a ((S ∩ T).image (X t.1 ∘ t.2)) := by
  have h := Removal.removeExtra ν X hX a a (S ∩ T) S (S ∩ T) (T \ S)
    Finset.inter_subset_left Finset.inter_subset_left Finset.sdiff_disjoint
  have he : T \ S ∪ S ∩ T = T := by rw [Finset.inter_comm, Finset.sdiff_union_inter]
  rw [he] at h
  filter_upwards [h] with t ht
  intro d hd hd'
  apply (ht d hd hd').trans
  refine face_below.mpr ⟨Below.refl _, ?_⟩
  intro z hz
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
  exact (hx t.1 (t.2 j)).trans (point_le_face _ (Finset.mem_image_of_mem _ hj))

omit [IsProbabilityMeasure ν] in
/-- Fair finite address tuples are injective almost surely. The singleton
test for the identity branch already implies distinctness. -/
theorem ae_injective_addresses (m : ℕ) : ∀ᵐ t ∂joint ν m, Injective t.2 := by
  let b := actualDegree (fun _ => false)
  have h : ∀ᵐ t ∂joint ν m, ∀ i j, i ≠ j → t.2 i ≠ t.2 j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun hij => ?_
    have hs := ae_separation ν b (fun _ => id) measurable_snd (fun _ => continuous_id)
      (fun _ => injective_id) {j} i (by simpa using hij)
    filter_upwards [hs] with t ht he
    apply ht
    rw [he]
    exact point_le_face _ (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))
  exact h.mono fun _ ht i j he => Classical.byContradiction fun hne => ht i j hne he

include hX in
/-- A simultaneous version for use after the edge-product calculation. -/
theorem remove_all_addresses (hab : a ≼ b)
    (hx : ∀ w z, actualDegree z ≼ actualDegree (X w z)) :
    ∀ᵐ t ∂joint ν m, ∀ d, d ≼ face a (S.image (X t.1 ∘ t.2)) →
      d ≼ face b (T.image (X t.1 ∘ t.2)) →
      d ≼ face (face a ((S ∩ T).image (X t.1 ∘ t.2))) (Finset.univ.image t.2) →
      d ≼ face a ((S ∩ T).image (X t.1 ∘ t.2)) := by
  filter_upwards [remove_outside ν X hX S T hab, remove_inside ν X hX S T a hx] with _ ho hi
  exact fun d hd he hf => hi d hd (ho d he hf)

end
end PFJ
