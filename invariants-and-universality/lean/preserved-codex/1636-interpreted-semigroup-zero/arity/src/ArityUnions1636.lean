import AritySigma1636

/-! Countable unions of evaluated tests. Locality of the entire
σ-algebra predicate is essential to handle moving members. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A]

def BorelEvent (I X : Name A) (p : Name A → A) : Prop :=
  ∃ T : Name A, (∀ z, mem z T = mem z X ⊓ p z) ∧
    ∀ V, TupleBorel (obj V I) (obj V X) (obj V T)

theorem variable_members {J : Type} (r : J → Name A)
    {I X : Name A} (h : ∀ j V, TupleBorel (obj V I) (obj V X) (obj V (r j))) :
    ∀ V, ∀ t ∈ obj V (listName r), TupleBorel (obj V I) (obj V X) t :=
  Local.list (S := fun V t => TupleBorel (obj V I) (obj V X) t) r
    (fun s => (SectionName.raw I).tuple_borel (.raw X) (.raw s)) h

theorem BorelEvent.count {I X : Name A} {J : Type} [Countable J] [Nonempty J]
    {p : J → Name A → A} (h : ∀ j, BorelEvent I X (p j)) :
    BorelEvent I X (fun z => ⨆ j, p j z) := by
  unfold BorelEvent at h
  choose r er hr using h
  let f (z : Name A) := ⨆ j, mem z (r j)
  have hf : Stable f := Stable.any fun _ => Stable.inside _
  let T := restrictSet X f
  have e (z) : mem z T = mem z X ⊓ ⨆ j, p j z := by
    rw [show T = restrictSet X f from rfl,restrict_eq hf]
    simp only [f,er,← inf_iSup_eq,inf_left_idem]
  refine ⟨T,e,fun V => ⟨?_,?_⟩⟩
  · intro x hx
    obtain ⟨z,rfl⟩ := onto V x
    rw [mem_obj,e] at hx
    exact V.up inf_le_left hx
  · intro M hm
    refine hm.1.2.2.2.2 (obj V (listName r)) (listed_countable _ V)
      (fun x hx => (variable_members r hr V x hx).2 M hm) _ (fun x => ?_)
    obtain ⟨z,rfl⟩ := onto V x
    dsimp only
    rw [mem_obj,show T = restrictSet X f from rfl,restrict_eq hf,both,mem_obj,listed_exists]

theorem BorelEvent.compl {I X : Name A} {p : Name A → A} (h : BorelEvent I X p) :
    BorelEvent I X (fun z => (p z)ᶜ) := by
  obtain ⟨T,e,h⟩ := h
  let S := restrictSet X (fun z => (mem z T)ᶜ)
  have eq (z) : mem z S = mem z X ⊓ (mem z T)ᶜ := restrict_eq (Stable.inside T).not X z
  refine ⟨S,fun z => ?_,fun V => ⟨?_,?_⟩⟩
  · rw [eq,e,compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]
  · intro x hx
    obtain ⟨z,rfl⟩ := onto V x
    rw [mem_obj,eq] at hx
    exact V.up inf_le_left hx
  · intro M hm
    refine hm.1.2.2.2.1 _ ((h V).2 M hm) _ fun x => ?_
    obtain ⟨z,rfl⟩ := onto V x
    dsimp only
    rw [mem_obj,eq,both,mem_obj,mem_obj,V.neg]
end IU.Model1636.Extension
