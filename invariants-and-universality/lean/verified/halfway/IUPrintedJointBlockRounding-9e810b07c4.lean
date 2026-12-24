import IUPrintedFiniteBlockCollapse
import IUPrintedBoundingNumber

open Set Function Ordinal Order Filter Cardinal
open scoped Classical Cardinal
namespace InvariantsUniversality.Chapter1
noncomputable section
universe u v w

theorem printed_countable_Iic_of_Iio {a : Ordinal.{u}} (hc : Countable (Iio a)) :
    Countable (Iic a) := by
  have eq : Iic a=insert a (Iio a) := by
    ext x
    simp only [mem_Iic,mem_insert_iff,mem_Iio]
    exact le_iff_eq_or_lt
  rw [eq]
  exact ((countable_coe_iff.1 hc).insert _).to_subtype

/-- Indexed scalar interval banks admit a common allowed numerical bound
per rule after shortening, whenever the endpoints admit those bounds.
Large collections of maximum rules do not enter the domination count. -/
theorem printed_joint_block_rounding
    {J : Type v} {I : Type w}
    (a : ℕ→Ordinal.{u}) (hc : ∀ n,Countable (Iio (a n))) (B : ∀ n,BlockTape (a n))
    (S T : I→Set J) (allowed : I→Ordinal.{u}→Prop)
    (down : ∀ k {s t},s≤t→allowed k t→allowed k s)
    (small : Cardinal.mk ↑(noMaxTargets T allowed)<Cardinal.lift.{v} printedBoundingNumber)
    (j : ℕ→J→Ordinal.{u}) (hj : ∀ n,intervalAdmissible (a n) S T allowed (j n))
    (endpoint : ∀ k,∃ d,allowed k d ∧
        ∀ n,tail ((B n).round (cut (j n) (T k))) ((B n).round (cut (j n) (S k)))≤d) :
    ∃ w : ℕ→J→Ordinal.{u},
      (∀ n i,w n i≤j n i) ∧ (∀ n,intervalAdmissible (a n) S T allowed (w n)) ∧
      (∀ n U,(B n).round (cut (w n) U)=(B n).round (cut (j n) U)) ∧
      (∀ n U,tail (a n) (cut (w n) U)=tail (a n) (cut (j n) U)) ∧
      ∀ k,∃ d,allowed k d ∧ ∀ n,cut (w n) (T k)≤cut (w n) (S k)+d := by
  let D := noMaxTargets T allowed
  have hv (n : ℕ) := (hj n).1
  have existsEnum (n : ℕ) : ∃ e : ℕ→Iic (a n),Surjective e := by
    let _ : Countable (Iic (a n)) := printed_countable_Iic_of_Iio (hc n)
    let _ : Nonempty (Iic (a n)) := ⟨⟨a n,mem_Iic.2 le_rfl⟩⟩
    exact exists_surjective_nat _
  choose enum he using existsEnum
  have existsIdx (U : D) (n : ℕ) : ∃ k,(enum n k).val=cut (j n) U.val := by
    obtain ⟨k,hk⟩ := he n ⟨cut (j n) U.val,cut_le_height (hv n) _⟩
    exact ⟨k,congrArg Subtype.val hk⟩
  choose idx hi using existsIdx
  obtain ⟨g,hg⟩ := printedEventuallyBounded_of_small_index idx small
  let L (n : ℕ) := List.ofFn (fun i : Fin (g n+1)=>(enum n i.val).val)
  have listBound (n : ℕ) (z : Ordinal.{u}) (h : z∈L n) : z≤a n := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 h
    exact (enum n i.val).property
  choose f hf using (fun n=>printedBlockCollapse_finite (B n) J (L n) (listBound n))
  let w (n : ℕ) := (f n).run∘j n
  have below (n : ℕ) (i : J) : w n i≤j n i := (f n).contracts _
  have bound (n : ℕ) (i : J) : w n i≤a n := (below n i).trans (hv n i)
  have relate (n : ℕ) (U : Set J) : cut (w n) U=(f n).run (cut (j n) U) :=
    (f n).cut_eq _ (hv n) U
  have keep (n : ℕ) (U : Set J) : (B n).round (cut (w n) U)=(B n).round (cut (j n) U) := by
    rw [relate]
    exact (f n).round_invariant _
  have admiss (n : ℕ) : intervalAdmissible (a n) S T allowed (w n) := by
    refine ⟨bound n,fun k=>?_⟩
    rw [relate,relate]
    exact down k ((f n).short _ _) ((hj n).2 k)
  refine ⟨w,below,admiss,keep,?_,?_⟩
  · intro n U
    rw [← (B n).round_sameTail (cut_le_height (bound n) U),
      ← (B n).round_sameTail (cut_le_height (hv n) U),keep]
  · intro k
    let len (n : ℕ) := tail (cut (w n) (T k)) (cut (w n) (S k))
    by_cases mm : hasMaximumAt allowed k
    · obtain ⟨d,hD,hMAX⟩ := mm
      exact ⟨d,hD,fun n=>(Ordinal.le_add_sub _ _).trans (add_le_add_right (hMAX _ ((admiss n).2 k)) _)⟩
    · have observed : T k∈D := ⟨k,mm,rfl⟩
      obtain ⟨N,hN⟩ := eventually_atTop.1 (hg ⟨T k,observed⟩)
      obtain ⟨d,hd,all⟩ := endpoint k
      have event (n : ℕ) (hn : N≤n) : len n≤d := by
        have listed : cut (j n) (T k)∈L n := List.mem_ofFn.2
          ⟨⟨idx ⟨T k,observed⟩ n,Nat.lt_succ_of_le (hN n hn)⟩,hi _ _⟩
        have changed : cut (w n) (T k)=(B n).round (cut (j n) (T k)) :=
          (relate n _).trans (hf n _ listed)
        have floor : (B n).round (cut (j n) (S k))≤cut (w n) (S k) :=
          (keep n _).symm ▸ ((B n).round_largest _).2.1
        change tail (cut (w n) (T k)) (cut (w n) (S k))≤d
        rw [changed]
        exact (tail_antitone _ floor).trans (all n)
      let F := insert d (Set.range (fun n : Fin N=>len n.val))
      let _ : Finite ↑F := ((Set.finite_range (fun n : Fin N=>len n.val)).insert d).to_subtype
      let _ : Nonempty ↑F := ⟨⟨d,mem_insert _ _⟩⟩
      obtain ⟨max,hmax⟩ := Finite.exists_max (fun x : F=>x.val)
      have isAllowed : allowed k max.val := by
        rcases Set.mem_insert_iff.1 max.property with he|⟨n,he⟩
        · exact he.symm ▸ hd
        · exact he ▸ (admiss n.val).2 k
      refine ⟨max.val,isAllowed,fun n=>?_⟩
      have le : len n≤max.val := by
        rcases le_or_gt N n with hn|hn
        · exact (event n hn).trans (hmax ⟨d,mem_insert _ _⟩)
        · exact hmax ⟨len n,mem_insert_of_mem _ ⟨⟨n,hn⟩,rfl⟩⟩
      exact (Ordinal.le_add_sub _ _).trans (add_le_add_right le _)

/-- The scalar common-height instance has an endpoint cap automatically:
the complete bank of rounded intervals is finite, and every member of
it is individually allowed, as witnessed by a two-cut collapse. -/
theorem printed_common_height_endpointCaps
    {J : Type v} {I : Type w} {a : Ordinal.{u}} (B : BlockTape a)
    (S T : I→Set J) (allowed : I→Ordinal.{u}→Prop)
    (down : ∀ k {s t},s≤t→allowed k t→allowed k s)
    (j : ℕ→J→Ordinal.{u}) (hj : ∀ n,intervalAdmissible a S T allowed (j n)) :
    ∀ k,∃ d,allowed k d ∧
      ∀ n,tail (B.round (cut (j n) (T k))) (B.round (cut (j n) (S k)))≤d := by
  intro k
  let len (n : ℕ) := tail (B.round (cut (j n) (T k))) (B.round (cut (j n) (S k)))
  have ok (n : ℕ) : allowed k (len n) := by
    let s := cut (j n) (S k)
    let t := cut (j n) (T k)
    have list : ∀ x∈([s,t] : List Ordinal.{u}),x≤a := by
      intro x h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl <;> exact cut_le_height (hj n).1 _
    obtain ⟨f,hf⟩ := printedBlockCollapse_finite B J [s,t] list
    have le := f.short s t
    rw [hf s (by simp),hf t (by simp)] at le
    exact down k le ((hj n).2 k)
  let E := {x | B.endpt x}
  let R := (fun p : Ordinal.{u}×Ordinal.{u}=>tail p.1 p.2) '' (E×ˢE)
  have finite : (range len).Finite := by
    have fR : R.Finite := (B.allEndpointsFinite.prod B.allEndpointsFinite).image _
    apply fR.subset
    rintro _ ⟨n,rfl⟩
    exact ⟨(B.round (cut (j n) (T k)),B.round (cut (j n) (S k))),
      ⟨(B.round_largest _).1,(B.round_largest _).1⟩,rfl⟩
  let _ : Finite ↑(range len) := finite.to_subtype
  let _ : Nonempty ↑(range len) := ⟨⟨len 0,mem_range_self 0⟩⟩
  obtain ⟨d,hd⟩ := Finite.exists_max (fun x : range len=>x.val)
  obtain ⟨n,hn⟩ := d.property
  exact ⟨d.val,hn ▸ ok n,fun m=>hd ⟨len m,mem_range_self m⟩⟩

theorem printed_common_height_dominates
    {J : Type v} {I : Type w} {a : Ordinal.{u}} (hc : Countable (Iio a))
    (S T : I→Set J) (allowed : I→Ordinal.{u}→Prop)
    (down : ∀ k {s t},s≤t→allowed k t→allowed k s)
    (small : Cardinal.mk ↑(noMaxTargets T allowed)<Cardinal.lift.{v} printedBoundingNumber)
    (j : ℕ→J→Ordinal.{u}) (hj : ∀ n,intervalAdmissible a S T allowed (j n)) :
    ∃ v,intervalAdmissible a S T allowed v ∧
      ∀ n U,tail a (cut v U)≤tail a (cut (j n) U) := by
  obtain ⟨B⟩ := existsBlockTape a
  have h := printed_common_height_endpointCaps B S T allowed down j hj
  obtain ⟨w,_,hw,_,tails,uniform⟩ :=
    printed_joint_block_rounding (fun _=>a) (fun _=>hc) (fun _=>B) S T allowed down small j hj h
  let W := Set.range w
  let v := vectorSup W
  have bounded : ∀ y∈W,∀ i,y i≤a := by rintro _ ⟨n,rfl⟩; exact (hw n).1
  refine ⟨v,⟨fun i=>(vectorSup_le_iff bounded i).2 (fun y hy=>bounded y hy i),?_⟩,?_⟩
  · intro k
    obtain ⟨d,hd,le⟩ := uniform k
    have l := closedRule_vectorSup bounded (S k) (T k) (e:=d) (by rintro _ ⟨n,rfl⟩; exact le n)
    exact down k (Ordinal.sub_le.2 l) hd
  · intro n U
    rw [← tails n U]
    exact tail_antitone a ((cut_vectorSup_le_iff bounded U).1 le_rfl _ (mem_range_self n))

#print axioms printed_joint_block_rounding
#print axioms printed_common_height_endpointCaps
#print axioms printed_common_height_dominates
end
end InvariantsUniversality.Chapter1
