import ArityRoster1636

/-! The finite product of rosters exhausts the internal function set.
Only finite meets are taken inside an ultrafilter. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A J K : Type} [CompleteBooleanAlgebra A] {I D : Name A}
    {r : J → Name A} {s : K → Name A}

theorem finite_cases [Nonempty K] (V : Ultra A) (p : J → K → A)
    (h : ∀ j, V.holds (⨆ k, p j k)) (t : Finset J) :
    V.holds (⨆ f : J → K, ⨅ j ∈ t, p j (f j)) := by
  induction t using Finset.induction_on with
  | empty =>
    refine V.up (le_iSup_of_le (Classical.arbitrary (J → K)) ?_) V.top
    exact le_iInf fun i => le_iInf fun hi => (Finset.notMem_empty i hi).elim
  | @insert a t _ ih =>
    refine V.up ?_ (V.meet (h a) ih)
    rw [iSup_inf_eq]
    refine iSup_le fun k => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun f => le_iSup_of_le (Function.update f a k)
      (le_iInf fun i => le_iInf fun hi => ?_)
    by_cases e : i = a
    · subst i;rw [Function.update_self];exact inf_le_left
    · rw [Function.update_of_ne e]
      exact inf_le_right.trans (iInf₂_le i ((Finset.mem_insert.mp hi).resolve_left e))

def tupleNames (r : J → Name A) (s : K → Name A) (u : J → K) := zipName r (s ∘ u)

theorem tuple_cover [Fintype J] [Nonempty K] (h : Listing I r) (k : Listing D s)
    (V : Ultra A) (t : Name A) (ht : Arr (obj V t) (obj V I) (obj V D)) :
    obj V t ∈ obj V (listName (tupleNames r s)) := by
  let p (i : J) (a : K) := mem (pair (r i) (s a)) t
  have each (i) : V.holds (⨆ a, p i a) := by
    obtain ⟨z,hz,he⟩ := ht.value (x := obj V (r i)) (V.up (h.entry i) V.top)
    rw [k.as_list V] at hz
    have q := (exists_mem V (listName s) (stable_edge t (r i))
      (Q := fun y => Edge (obj V t) (obj V (r i)) y)
      (fun y => edge_obj V ..)).mp ⟨z,hz,he⟩
    simpa only [listName,weight,item,idx,top_inf_eq] using q
  obtain ⟨b,hb⟩ := (SectionName.raw t).arrow (.raw I) (.raw D)
  have mix := finite_cases V p each Finset.univ
  rw [mem_obj,list_mem]
  refine V.up ?_ (V.meet ((hb V).mp ht) mix)
  rw [inf_iSup_eq]
  refine iSup_le fun u => le_iSup_of_le u (detected fun W hw => ?_)
  obtain ⟨ha,hc⟩ := (both W).mp hw
  have arr := (hb W).mpr ha
  have z := zip_arr W h (Y := D) (s := s ∘ u) (fun _ => k.entry _)
  refine (eq_obj W).mp (Arr.ext z arr ?_).symm
  rw [sub_obj]
  exact W.up (le_iInf fun i => le_himp_iff.mpr
    (inf_le_left.trans (iInf₂_le (show J from i) (Finset.mem_univ (show J from i))))) hc

theorem tuple_set [Fintype J] [Nonempty K] (h : Listing I r) (k : Listing D s)
    (V : Ultra A) : FunctionSet (obj V (listName (tupleNames r s))) (obj V I) (obj V D) := by
  intro G
  obtain ⟨t,rfl⟩ := onto V G
  exact ⟨Local.list (S := fun W g => Arr g (obj W I) (obj W D))
    (tupleNames r s) (fun x => (SectionName.raw x).arrow (.raw I) (.raw D))
    (fun u W => zip_arr W h (Y := D) (s := s ∘ u) fun _ => k.entry _) V _,
    tuple_cover h k V t⟩
end IU.Model1636.Extension
