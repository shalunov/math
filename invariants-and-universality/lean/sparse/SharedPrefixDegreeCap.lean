module

public import SharedPrefixProfiles

@[expose] public section
open scoped Cardinal
universe u
namespace IU.ValencyUpper
open IU.Root

noncomputable section
namespace LabeledNameGraph
variable {N : Type u} {κ θ : Cardinal.{u}} (D : LabeledNameGraph N κ θ)

theorem listed_no_later {x y : D.RawCopies} (hx : D.g x.1 < D.entry x.1)
    (hxy : D.copyGraph.Adj x y) : D.entry y.1 ≤ D.entry x.1 := by
  by_contra! h
  have hlabel := hxy.2.1.1 h
  exact (hx.trans h).not_ge (hlabel.trans (le_max_right _ _))

theorem earlier_neighbor_unlisted {x y : D.RawCopies}
    (hxy : D.copyGraph.Adj x y) (h : D.entry y.1 < D.entry x.1) :
    D.entry y.1 ≤ D.label y.1 := h.le.trans (hxy.2.1.2 h)

/-- If two neighbors carry the same name at the same entry and their
bound is at least the center's bound, every one of their bags agrees
with the center, so the copies coincide. -/
theorem same_name_high_neighbor_eq {x y z : D.RawCopies}
    (hxy : D.copyGraph.Adj x y) (hxz : D.copyGraph.Adj x z)
    (hname : y.1 = z.1) (he : D.entry y.1 = D.entry x.1)
    (hg : D.g x.1 ≤ D.g y.1) : y = z := by
  rcases y with ⟨y,Y⟩
  rcases z with ⟨z,Z⟩
  change y = z at hname
  subst z
  congr 1
  funext s hLo hHi
  have hLoX := hg.trans hLo
  have hHiX := hHi.trans_le he.le
  exact (hxy.2.2.1 he.symm s hLoX hHiX hLo hHi).symm.trans
    (hxz.2.2.1 he.symm s hLoX hHiX hLo hHi)

/-- For both first-sort cases (earlier and not lower at the same entry),
the underlying name already determines the neighbor of this center. -/
theorem same_name_nonprefix_neighbor_eq {x y z : D.RawCopies}
    (hx : D.g x.1 < D.entry x.1) (hxy : D.copyGraph.Adj x y) (hxz : D.copyGraph.Adj x z)
    (hname : y.1 = z.1)
    (hn : ¬ (D.entry y.1 = D.entry x.1 ∧ D.g y.1 < D.g x.1)) : y = z := by
  rcases lt_or_eq_of_le (D.listed_no_later hx hxy) with h | he
  · exact D.raw_ext_unlisted hname (D.earlier_neighbor_unlisted hxy h)
  · exact D.same_name_high_neighbor_eq hxy hxz hname he (le_of_not_gt (fun hg => hn ⟨he,hg⟩))

theorem prefixToken_name_eq {y z : D.RawCopies} (r : DegreeCode κ)
    (hy : D.g y.1 < r.value) (hyb : r.value < D.entry y.1)
    (hz : D.g z.1 < r.value) (hzb : r.value < D.entry z.1)
    (h : D.prefixToken y r hy hyb = D.prefixToken z r hz hzb) : y.1 = z.1 := by
  have he := Sum.inr.inj ((D.tokenEquiv r).symm.injective h)
  exact congrArg (fun p : Σ z : {z : N // D.g z < r.value},
    ∀ s : D.PrefixSlots z.val r, SmallSubset (D.Token s.val) s.val.value => p.1.val) he

/-- A lower-prefix token determines precisely the slots where overlap
with the center need not hold; overlap determines all the remaining slots. -/
theorem same_prefix_neighbor_eq {x y z : D.RawCopies}
    (hx : D.g x.1 < D.entry x.1) (hxy : D.copyGraph.Adj x y) (hxz : D.copyGraph.Adj x z)
    (heY : D.entry y.1 = D.entry x.1) (heZ : D.entry z.1 = D.entry x.1)
    (hsmallY : D.g y.1 < (D.startSlot hx).value)
    (hsmallZ : D.g z.1 < (D.startSlot hx).value)
    (h : D.prefixToken y (D.startSlot hx) hsmallY (by rw [D.startSlot_value,heY]; exact hx) =
         D.prefixToken z (D.startSlot hx) hsmallZ (by rw [D.startSlot_value,heZ]; exact hx)) :
    y = z := by
  let r := D.startSlot hx
  have hR : r.value = D.g x.1 := D.startSlot_value hx
  have hyb : r.value < D.entry y.1 := by rw [hR,heY]; exact hx
  have hzb : r.value < D.entry z.1 := by rw [hR,heZ]; exact hx
  have hn := D.prefixToken_name_eq r hsmallY hyb hsmallZ hzb h
  rcases y with ⟨y,Y⟩
  rcases z with ⟨z,Z⟩
  change y = z at hn
  subst z
  have hp : D.lowerPrefix ⟨y,Y⟩ r hyb = D.lowerPrefix ⟨y,Z⟩ r hzb :=
    eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj ((D.tokenEquiv r).symm.injective h))).2
  congr 1
  funext s hLo hHi
  rcases lt_or_ge s.value r.value with hlt | hge
  · exact congrFun hp ⟨s,hLo,hlt⟩
  · have hsLoX : D.g x.1 ≤ s.value := hR ▸ hge
    have hsHiX : s.value < D.entry x.1 := hHi.trans_le heY.le
    exact (hxy.2.2.1 heY.symm s hsLoX hsHiX hLo hHi).symm.trans
      (hxz.2.2.1 heY.symm s hsLoX hsHiX hLo hHi)

/-- The injection of the ambient (unthinned) neighborhood into the
center's first list. An earlier or high same-entry neighbor uses its
name token; a lower same-entry neighbor uses its exact prefix token. -/
noncomputable def neighborTag (x : D.RawCopies) (hx : D.g x.1 < D.entry x.1)
    (y : D.copyGraph.neighborSet x) : (D.startBag x hx).val := by
  classical
  have hbag := y.property.2.2.2.1 hx
  exact if h : D.entry y.val.1 = D.entry x.1 ∧ D.g y.val.1 < (D.startSlot hx).value then
    ⟨D.prefixToken y.val (D.startSlot hx) h.2 (by rw [D.startSlot_value,h.1]; exact hx),hbag.2 h.1 h.2⟩
  else ⟨D.nameToken (D.startSlot hx) y.val.1,hbag.1⟩

theorem neighborTag_injective (x : D.RawCopies) (hx : D.g x.1 < D.entry x.1) :
    Function.Injective (D.neighborTag x hx) := by
  classical
  intro y z h
  apply Subtype.ext
  have hval := congrArg (fun p : (D.startBag x hx).val => p.val) h
  by_cases hy : D.entry y.val.1 = D.entry x.1 ∧ D.g y.val.1 < (D.startSlot hx).value
  · by_cases hz : D.entry z.val.1 = D.entry x.1 ∧ D.g z.val.1 < (D.startSlot hx).value
    · have ht :
          D.prefixToken y.val (D.startSlot hx) hy.2 (by rw [D.startSlot_value,hy.1]; exact hx) =
          D.prefixToken z.val (D.startSlot hx) hz.2 (by rw [D.startSlot_value,hz.1]; exact hx) := by
        simpa only [neighborTag,dite_eq_left hy,dite_eq_left hz] using hval
      exact D.same_prefix_neighbor_eq hx y.property z.property hy.1 hz.1 hy.2 hz.2 ht
    · have ht :
          D.prefixToken y.val (D.startSlot hx) hy.2 (by rw [D.startSlot_value,hy.1]; exact hx) =
          D.nameToken (D.startSlot hx) z.val.1 := by
        simpa only [neighborTag,dite_eq_left hy,dite_eq_right hz] using hval
      exact (D.nameToken_ne_prefixToken _ _ _ _ _ ht.symm).elim
  · by_cases hz : D.entry z.val.1 = D.entry x.1 ∧ D.g z.val.1 < (D.startSlot hx).value
    · have ht :
          D.nameToken (D.startSlot hx) y.val.1 =
          D.prefixToken z.val (D.startSlot hx) hz.2 (by rw [D.startSlot_value,hz.1]; exact hx) := by
        simpa only [neighborTag,dite_eq_right hy,dite_eq_left hz] using hval
      exact (D.nameToken_ne_prefixToken _ _ _ _ _ ht).elim
    · have ht : D.nameToken (D.startSlot hx) y.val.1 = D.nameToken (D.startSlot hx) z.val.1 := by
        simpa only [neighborTag,dite_eq_right hy,dite_eq_right hz] using hval
      exact D.same_name_nonprefix_neighbor_eq hx y.property z.property
        (D.nameToken_injective _ ht) (by simpa only [D.startSlot_value] using hy)

theorem listed_raw_valency_le (x : D.RawCopies) (hx : D.g x.1 < D.entry x.1) :
    valency D.copyGraph x ≤ D.g x.1 := by
  exact ((Cardinal.mk_le_of_injective (D.neighborTag_injective x hx)).trans
    (D.startBag x hx).property).trans_eq (D.startSlot_value hx)

/-- At the bottom no smaller bound exists. The neighborhood injects into
the actual set of D-neighbors named in the bottom bag. -/
theorem bottom_raw_valency_le (x : D.RawCopies) (hx : D.label x.1 < θ)
    (hv : D.BottomValid x) : valency D.copyGraph x ≤ D.label x.1 := by
  let f (y : D.copyGraph.neighborSet x) : D.bottomNeighbours x hx :=
    ⟨y.val.1, y.property.1,(y.property.2.2.2.1 (D.low_listed hx)).1⟩
  have hf : Function.Injective f := by
    intro y z h
    apply Subtype.ext
    apply D.same_name_nonprefix_neighbor_eq (D.low_listed hx) y.property z.property
    · exact congrArg (fun v : D.bottomNeighbours x hx => v.val) h
    · rintro ⟨_,hg⟩
      exact (not_lt_of_ge (le_max_left θ (D.label y.val.1)))
        (hg.trans_le (max_eq_left hx.le).le)
  exact (Cardinal.mk_le_of_injective hf).trans (hv hx)

theorem cappedCopy_valency_le_raw (keep : Set D.RawCopies) (x : D.CappedCopies keep) :
    valency (D.cappedCopyGraph keep) x ≤ valency D.copyGraph x.val := by
  let f (y : (D.cappedCopyGraph keep).neighborSet x) : D.copyGraph.neighborSet x.val :=
    ⟨y.val.val,y.property⟩
  exact Cardinal.mk_le_of_injective (f := f) (fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : D.copyGraph.neighborSet x.val => z.val) h)))

/-- Actual degree cap for the printed graph after the second selection.
hKeep is a size bound on retained copies through each entry, entirely
independent of the graph adjacency and of the conclusion. -/
theorem cappedCopy_actual_valency_bound (keep : Set D.RawCopies)
    (hKeep : ∀ r, θ ≤ r → r < κ → Cardinal.mk {z : keep // D.entry z.val.1 ≤ r} ≤ r)
    (x : D.CappedCopies keep) :
    valency (D.cappedCopyGraph keep) x ≤ D.label x.val.1 := by
  by_cases hx : D.label x.val.1 < θ
  · exact (D.cappedCopy_valency_le_raw keep x).trans (D.bottom_raw_valency_le x.val hx x.property.2)
  · by_cases hlist : D.g x.val.1 < D.entry x.val.1
    · exact ((D.cappedCopy_valency_le_raw keep x).trans (D.listed_raw_valency_le x.val hlist)).trans_eq
        (max_eq_right (le_of_not_gt hx))
    · have hdeg : D.entry x.val.1 ≤ D.label x.val.1 :=
        le_of_not_gt (fun h => hlist ((D.g_lt_entry_iff _).mpr h))
      let f (y : (D.cappedCopyGraph keep).neighborSet x) :
          {z : keep // D.entry z.val.1 ≤ D.label x.val.1} :=
        ⟨⟨y.val.val,y.val.property.1⟩,by
          have hxy : D.copyGraph.Adj x.val y.val.val := y.property
          rcases le_or_gt (D.entry y.val.val.1) (D.entry x.val.1) with hh | hh
          · exact hh.trans hdeg
          · exact hxy.2.1.1 hh⟩
      apply (Cardinal.mk_le_of_injective (f := f) (fun _ _ h =>
        Subtype.ext (Subtype.ext
          (congrArg (fun z : {z : keep // D.entry z.val.1 ≤ D.label x.val.1} => z.val.val) h)))).trans
      exact hKeep (D.label x.val.1) (le_of_not_gt hx) (D.label_lt_cap x.val.1)

end LabeledNameGraph
end

#print axioms LabeledNameGraph.neighborTag_injective
#print axioms LabeledNameGraph.bottom_raw_valency_le
#print axioms LabeledNameGraph.cappedCopy_actual_valency_bound

end IU.ValencyUpper

