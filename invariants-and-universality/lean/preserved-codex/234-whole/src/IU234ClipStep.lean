import IU234RankSlice

/-! Relative-cylinder avoidance in a fixed positive clipped tail. -/
open Set Filter Topology Function
open InvariantsUniversality.PrimeExtension InvariantsUniversality.Resampling
open scoped Classical
noncomputable section
namespace IU234.Direct

def Allowed (p : Tape) (m : ℕ) (S : Set ℕ) (x : Tape) :=
  Ag m x p ∧ ∀ i, m ≤ i → x i = true → i ∈ S

theorem positive_tail (K : BitIdeal ℕ) (fin : K.ContainsFinite) {S : Set ℕ}
    (pos : S ∉ K.sets) (m : ℕ) : S ∩ Ici m ∉ K.sets := by
  intro h
  apply pos
  apply K.mono_mem _ (K.union_mem (fin _ (finite_Iio m)) h)
  intro i hi
  exact (lt_or_ge i m).imp_right fun hm => ⟨hi,hm⟩

theorem clip_allowed (p : Tape) (m : ℕ) (S : Set ℕ) (z : S → Bool) :
    Allowed p m S (clip p m S z) := by
  refine ⟨fun i hi => ite_eq_left hi,fun i hi he => ?_⟩
  by_contra h
  simp [clip,mix,not_lt.mpr hi,maskExtend,h] at he

theorem clip_recover (p : Tape) (m : ℕ) (S : Set ℕ) (x : Tape) (hx : Allowed p m S x) :
    clip p m S (fun i => x i.val) = x := by
  funext i
  by_cases h : i < m
  · exact (ite_eq_left h).trans (hx.1 i h).symm
  · simp only [clip,mix,ite_eq_right h,maskExtend]
    by_cases a : i ∈ S
    · exact dite_eq_left a
    · rw [dite_eq_right a]
      cases eq : x i
      · rfl
      · exact (a (hx.2 i (le_of_not_gt h) eq)).elim

/-- Every input to the old slice with this extended prefix is excluded,
irrespective of how much of the positive tail is discarded later. -/
theorem cylinder_step (K : BitIdeal ℕ) (mk : K.Borel) (fin : K.ContainsFinite)
    (p : Tape) (m : ℕ) {S : Set ℕ} (pos : S ∉ K.sets)
    {G : Set Tape} (g : IsGδ G) (sub : G ⊆ K.codes) :
    ∃ (n : ℕ) (q : Tape), m < n ∧ Allowed p m S q ∧
      ∀ x, Allowed p m S x → Ag n x q → x ∉ G := by
  let T := S ∩ Ici m
  have hT : T ∉ K.sets := positive_tail K fin pos m
  let e := enumTail (show T.Infinite from fun hf => hT (fin T hf))
  let c : Tape → Tape := clip p m T ∘ reindex e
  have cc : Continuous c := (clip_cont _ _ _).comp (reindex e).continuous
  have me : IsMeagre (c ⁻¹' G) := IsMeagre.mono (preimage_mono sub)
    (slice_meagre K mk fin p m inter_subset_right hT e)
  have nd := thin (g.preimage cc) me
  obtain ⟨z,hz⟩ : ∃ z, z ∉ closure (c ⁻¹' G) := by
    by_contra! hd
    have eq := eq_univ_of_forall hd
    rw [IsNowhereDense,eq,interior_univ] at nd
    exact univ_nonempty.ne_empty nd
  obtain ⟨b,hb⟩ := PiNat.exists_disjoint_cylinder isClosed_closure hz
  obtain ⟨L,hL⟩ := ((finite_Iio b).image (fun j => (e j).val)).bddAbove
  have ok := clip_allowed p m T (reindex e z)
  refine ⟨max L m + 1,c z,by omega,⟨ok.1,fun i hi ht => (ok.2 i hi ht).1⟩,?_⟩
  intro x hx agr he
  have hx' : Allowed p m T x := ⟨hx.1,fun i hi ht => ⟨hx.2 i hi ht,hi⟩⟩
  let v : T → Bool := fun i => x i.val
  let w := (reindex e).symm v
  have eq : c w = x := by
    unfold c w
    rw [comp_apply,Homeomorph.apply_symm_apply]
    exact clip_recover p m T x hx'
  have hw : w ∈ c ⁻¹' G := by rw [mem_preimage,eq]; exact he
  apply Set.disjoint_left.mp hb (subset_closure hw)
  apply PiNat.mem_cylinder_iff.mpr
  intro j hj
  have le : (e j).val ≤ L := hL ⟨j,hj,rfl⟩
  have ht : (e j).val ∈ T := (e j).property
  have lo : m ≤ (e j).val := ht.2
  change x (e j).val = z j
  rw [agr _ (show (e j).val < max L m + 1 by omega)]
  change clip p m T (reindex e z) (e j).val = z j
  simp only [clip,mix,ite_eq_right (not_lt.mpr lo),maskExtend,dite_eq_left ht]
  change z (e.symm (e j)) = z j
  rw [Equiv.symm_apply_apply]

end IU234.Direct
