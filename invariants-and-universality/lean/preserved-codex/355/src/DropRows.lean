import DropCopy
import IUGregoryActualKuratowskiUlamSections

open Set Function Filter Topology
open InvariantsUniversality.Chapter4.Interval
namespace IU355

abbrev Y := C × X
abbrev W := ℕ → Y
def J1 : Setoid X := Setoid.ker (range : X → Set C)
def F : Setoid Y where
  r a b := a.1 = b.1 ∧ J1.r a.2 b.2
  iseqv := ⟨fun _ => ⟨rfl,rfl⟩,fun h => ⟨h.1.symm,J1.symm h.2⟩,
    fun h k => ⟨h.1.trans k.1,J1.trans h.2 k.2⟩⟩

def tagged (a : Y) : X := fun n => Nat.casesOn n (tag false a.1) (fun i => tag true (a.2 i))

theorem tagged_cont : Continuous tagged := by
  apply continuous_pi
  rintro (_ | i)
  · exact (tag_cont false).comp continuous_fst
  · exact (tag_cont true).comp ((continuous_apply i).comp continuous_snd)

theorem tagged_inj : Injective tagged := fun _ _ h =>
  Prod.ext (tag_eq (congrFun h 0)).2 (funext fun i => (tag_eq (congrFun h (i+1))).2)

theorem tagged_sub (a b : Y) : range (tagged a) ⊆ range (tagged b) ↔
    a.1 = b.1 ∧ range a.2 ⊆ range b.2 := by
  constructor
  · intro h
    constructor
    · obtain ⟨j,e⟩ := h (mem_range_self (f := tagged a) 0)
      cases j with
      | zero => exact (tag_eq e).2.symm
      | succ _ => exact absurd (tag_eq e).1 (by decide)
    · rintro _ ⟨i,rfl⟩
      obtain ⟨j,e⟩ := h (mem_range_self (f := tagged a) (i+1))
      cases j with
      | zero => exact absurd (tag_eq e).1 (by decide)
      | succ j => exact ⟨j,(tag_eq e).2⟩
  · rintro ⟨t,s⟩ _ ⟨(_ | i),rfl⟩
    · exact ⟨0,congrArg (tag false) t.symm⟩
    · obtain ⟨j,e⟩ := s (mem_range_self i)
      exact ⟨j+1,congrArg (tag true) e⟩

theorem tagged_iff (a b : Y) : J1.r (tagged a) (tagged b) ↔ F.r a b := by
  change range (tagged a) = range (tagged b) ↔ a.1 = b.1 ∧ range a.2 = range b.2
  rw [Set.Subset.antisymm_iff,tagged_sub,tagged_sub,Set.Subset.antisymm_iff]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.1.symm,h.2.2⟩⟩

theorem maintains (G : Set Y) (h : G ∈ residual Y) :
    ∃ f : Y → G, Continuous f ∧ Injective f ∧ ∀ a b, F.r (f a).val (f b).val ↔ F.r a b := by
  obtain ⟨t,ht⟩ := (dense_of_mem_residual (eventually_comeager_sections h)).nonempty
  obtain ⟨g,c,i,mem,_,red⟩ := comeager_copy ht
  let f (a : Y) : G := ⟨(t,g (tagged a)),mem _⟩
  refine ⟨f,(continuous_const.prodMk (c.comp tagged_cont)).subtype_mk _,
    fun a b e => tagged_inj (i (congrArg (fun z : G => z.val.2) e)),fun a b => ?_⟩
  exact (and_iff_right (rfl : t = t)).trans ((red _ _).trans (tagged_iff a b))

theorem avoid {s : Set C} (o : IsOpen s) {x : C} (hx : x ∈ s) (t : C) :
    ∃ y ∈ s, y ≠ t := by
  have h := o.mem_nhds hx
  rw [nhds_pi] at h
  obtain ⟨I,Q,hQ,hI⟩ := Filter.mem_pi'.mp h
  obtain ⟨n,hn⟩ := Infinite.exists_notMem_finset I
  refine ⟨update x n (!t n),hI (fun i hi => ?_),?_⟩
  · rw [update_of_ne (show i ≠ n from fun e => hn (e ▸ hi))]
    exact mem_of_mem_nhds (hQ i)
  · intro e
    have a := congrFun e n
    simp [update_self] at a

theorem meagre (a : Y) : IsMeagre {b | F.r b a} := by
  have d : Dense {b : Y | b.1 ≠ a.1} := by
    refine dense_iff_inter_open.mpr fun s o ne => ?_
    obtain ⟨b,hb⟩ := ne
    obtain ⟨t,ht,diff⟩ := avoid (o.preimage (continuous_id.prodMk continuous_const))
      (show b.1 ∈ (fun t => (t,b.2)) ⁻¹' s from hb) a.1
    exact ⟨(t,b.2),ht,diff⟩
  exact Filter.mem_of_superset (residual_of_dense_open
    (isClosed_eq continuous_fst continuous_const).isOpen_compl d) (fun _ ne h => ne h.1)

theorem separate (i j : ℕ) (ne : i ≠ j) :
    ∀ᶠ z : W in residual W, (z i).1 ≠ (z j).1 := by
  refine residual_of_dense_open (isClosed_eq (continuous_apply i).fst
    (continuous_apply j).fst).isOpen_compl (dense_iff_inter_open.mpr ?_)
  rintro s op ⟨z,hz⟩
  let f (t : C) := update z i (t,(z i).2)
  have c : Continuous f := continuous_const.update _ (continuous_id.prodMk continuous_const)
  obtain ⟨t,ht,d⟩ := avoid (op.preimage c) (x := (z i).1) (by simpa [f] using hz) (z j).1
  refine ⟨f t,ht,?_⟩
  change (f t i).1 ≠ (f t j).1
  simpa [f,ne.symm] using d

end IU355
#print axioms IU355.maintains
