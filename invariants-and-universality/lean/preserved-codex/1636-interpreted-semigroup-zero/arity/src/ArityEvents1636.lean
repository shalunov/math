import ArityUnions1636

/-! Interpretation of the public named Borel codes. Cylinder coordinates
are read from arbitrary tuple graphs, including locally typed ones. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632 IU1633 IU1633.Names
open scoped Classical
variable {A J : Type} [CompleteBooleanAlgebra A] {I X : Name A}

theorem truth_eq {p q : A} (h : ∀ V : Ultra A, V.holds p ↔ V.holds q) : p = q :=
  le_antisymm (detected fun V => (h V).mp) (detected fun V => (h V).mpr)

theorem BorelEvent.constant (I X : Name A) (b : A) :
    BorelEvent I X (fun _ => b) := by
  let T := restrictSet X (fun _ => b)
  have e (z) : mem z T = mem z X ⊓ b := restrict_eq (Stable.const _) X z
  refine ⟨T,e,fun V => ⟨?_,?_⟩⟩
  · intro z h
    obtain ⟨a,rfl⟩ := onto V z
    rw [mem_obj,e] at h
    exact V.up inf_le_left h
  intro M hm
  by_cases h : V.holds b
  · have eq : obj V T = obj V X := by
      refine ext V fun z => ?_
      obtain ⟨a,rfl⟩ := onto V z
      rw [mem_obj,e,both,and_iff_left h,mem_obj]
    exact eq.symm ▸ hm.1.2.2.1
  · have eq : obj V T = null V := by
      refine ext V fun z => ?_
      obtain ⟨a,rfl⟩ := onto V z
      rw [mem_obj,e,both]
      exact iff_of_false (fun q => h q.2) (not_null V _)
    rw [eq];exact hm.1.2.1

theorem bit_at_value {V : Ultra A} {D Y G x y : Obj V}
    (h : Arr G D Y) (e : Edge G x y) (m : Obj V) :
    BitAt G x m ↔ m ∈ y :=
  ⟨fun ⟨_,k,u⟩ => (h.unique k e) ▸ u,fun u => ⟨_,e,u⟩⟩

theorem BorelEvent.coordinate (i : Name A) (n : ℕ)
    (hx : ∀ V, FunctionSet (obj V X) (obj V I) (reals V))
    (hi : ∀ V, obj V i ∈ obj V I) :
    BorelEvent I X (fun z => realRead z i n) := by
  obtain ⟨T,e⟩ := Local.cut (S := fun V z => BitAt z (obj V i) (obj V (num n)))
    (fun z => (SectionName.raw z).bit (.raw i) (.raw (num n))) X
  refine ⟨T,fun z => truth_eq fun V => ?_,fun V =>
    ⟨fun z hz => ((e V z).mp hz).1,fun _ h =>
      h.2 _ (hi V) _ (V.up (num_mem n) V.top) _ (e V)⟩⟩
  rw [← mem_obj,e,both,← mem_obj]
  refine and_congr_right fun hz => ?_
  have t := (hx V _).mp hz
  obtain ⟨a,_,ha⟩ := t.value (hi V)
  exact (bit_at_value t ha _).trans (by rw [← read_true V t ha];exact read_bit V _ n)

def readTuple (r : J → Name A) (z : Name A) (j : J) := realRead z (r j)

theorem borel_event (r : J → Name A)
    (hx : ∀ V, FunctionSet (obj V X) (obj V I) (reals V))
    (hr : ∀ j V, obj V (r j) ∈ obj V I)
    {p : IU1633.Test A J} (h : Hosts.Borel p) :
    BorelEvent I X (fun z => p (readTuple r z)) := by
  induction h with
  | const b => exact BorelEvent.constant I X b
  | coord j n => exact BorelEvent.coordinate _ n hx (hr j)
  | neg _ ih => exact ih.compl
  | @union K inst f _ ih =>
    rcases isEmpty_or_nonempty K with h|h
    · simpa only [iSup_of_empty] using BorelEvent.constant I X (⊥ : A)
    · exact BorelEvent.count (p := fun k z => f k (readTuple r z)) ih
end IU.Model1636.Extension
