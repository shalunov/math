import ArityPredicates1636

/-! Quantification over a varying list. A countable listing is witnessed
by a surjection inside the interpreted model. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A J : Type} [CompleteBooleanAlgebra A]
   {S : ∀ V : Ultra A, Obj V → Prop}

theorem Local.list (f : J → Name A)
    (h : ∀ x : Name A, Local (fun V => S V (obj V x)))
    (g : ∀ j V, S V (obj V (f j))) :
    ∀ V, ∀ x ∈ obj V (listName f), S V x := by
  obtain ⟨w,hw,e⟩ := Local.lift h
  intro V
  refine (forall_mem V (listName f) hw (Q := S V) (fun x => e x V)).mpr
    (V.up (le_iInf fun i => le_himp_iff.mpr ?_) V.top)
  change _ ≤ w (f i)
  exact detected fun W _ => (e _ W).mp (g i W)

theorem list_in (f : J → Name A) (i : J) (V : Ultra A) :
    obj V (f i) ∈ obj V (listName f) := V.up (entry_mem (listName f) i) V.top

theorem list_onto {D : Name A} {r : J → Name A} (l : Listing D r)
    (f : J → Name A) (V : Ultra A) :
    Surj (obj V (zipName r f)) (obj V D) (obj V (listName f)) := by
  refine ⟨zip_arr V l (fun i => entry_mem (listName f) i),?_⟩
  let P (W : Ultra A) (y : Obj W) := ∃ x ∈ obj W D, Edge (obj W (zipName r f)) x y
  refine Local.list (S := P) f ?_ ?_ V
  · intro y
    unfold P
    exact Local.ex fun x => ((SectionName.raw x).belongs (.raw _)).and
      ((SectionName.raw _).edge (.raw _) (.raw _))
  · exact fun i W => ⟨_,W.up (l.entry i) W.top,(edge_obj W ..).mpr
      (W.up (zip_one r f i _ _ reflN reflN) W.top)⟩

theorem listed_exists (V : Ultra A) (f : J → Name A) (x : Name A) :
    (∃ a ∈ obj V (listName f), obj V x ∈ a) ↔ V.holds (⨆ j, mem x (f j)) := by
  rw [exists_mem V _ (Stable.has x) (Q := fun a => obj V x ∈ a) (fun _ => Iff.rfl)]
  simp only [listName,weight,item,idx,top_inf_eq]

def Listed {U : Ultra A} (D : Obj U) := ∃ g, Surj g (omega U) D

theorem SectionName.listed {D : ∀ U : Ultra A, Obj U} (h : SectionName D) :
    Local (fun U => Listed (D U)) := by
  unfold Listed Surj
  exact Local.ex fun g => ((SectionName.raw g).arrow .om h).and
    (Local.all fun y => ((SectionName.raw y).belongs h).imp (Local.ex fun x =>
      ((SectionName.raw x).belongs .om).and ((SectionName.raw g).edge (.raw x) (.raw y))))

theorem listed_countable {I : Type} [Countable I] [Nonempty I] (f : I → Name A)
    (U : Ultra A) : Listed (obj U (listName f)) := by
  obtain ⟨g,hg⟩ := exists_surjective_nat I
  have e : obj U (listName f) = obj U (listName (f ∘ g)) := by
    refine ext U fun z => ?_
    obtain ⟨x,rfl⟩ := onto U z
    rw [mem_obj,mem_obj,list_mem,list_mem]
    exact iff_of_eq (congrArg U.holds (hg.iSup_comp (fun j => beq x (f j))).symm)
  rw [e]
  exact ⟨_,list_onto finite_list _ U⟩
end IU.Model1636.Extension
