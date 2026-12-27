import Readout1795

/-! The literal omission predicate for all shorter names, including
those whose ordinal value depends on the coordinate. -/
noncomputable section
namespace IU1795.Full
open Cardinal EastonBV EastonBV.Name EastonBV.SetFormula IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Full
universe u
variable {Ω X Y Z I : Type u} {κ θ q : Cardinal.{u}} {w : Ω}
variable {B : Type u} [CompleteBooleanAlgebra B] [Nontrivial I] (X : I → Type u)

/-- One table outside every row of the given shorter array. -/
def avoid (κ : Cardinal.{u}) (Q : Name B) : B :=
  allNameAll Q fun J => allNameAll (space J (decoders B I κ)) fun W =>
    allNameSome (tables B X) fun A => (row X κ J W A)ᶜ

theorem avoid_eq (κ : Cardinal.{u}) (Q : Name B) :
    avoid X κ Q = allNameAll Q (fun J => (arrays X κ J)ᶜ) := by
  unfold avoid arrays allNameAll allNameSome
  simp only [himp_eq,compl_iSup,compl_iInf,compl_sup,compl_inf,compl_compl]
  simp only [inf_comm,sup_comm]

theorem avoidOfNames (h : OnAxes B κ θ X) :
    continuum B κ ≤ avoid X κ (ord B (2 ^ κ)) := by
  unfold avoid allNameAll allNameSome
  refine le_iInf fun J => le_himp_iff.mpr (le_iInf fun W => le_himp_iff.mpr ?_)
  obtain ⟨A,ha⟩ := h.lower J W
  exact le_iSup_of_le A ha

variable {J : Obj Ω}

theorem arraysAt (r : Code w J Y) (κ : Cardinal.{u}) :
    w ∈ arrays X κ J ↔ ∃ d : Y → Rule κ I, ∀ a : Tuple X → Bits, ∃ j, ReadsFaces X κ (d j) a := by
  rw [arrays,someAt]
  constructor
  · rintro ⟨W,hW,u⟩
    obtain ⟨d,hd⟩ := (r.arrow (rules w I κ)).cover _ hW
    refine ⟨d,fun a => ?_⟩
    let t : sites X → Bits := fun s => a s.2
    exact (rowAt X r hd (.refl ((sheets X w).put t))).mp
      ((allAt _ _).mp u _ ((sheets X w).typed t))
  · rintro ⟨d,hd⟩
    refine ⟨_,(r.arrow (rules w I κ)).typed d,(allAt _ _).mpr fun A hA => ?_⟩
    obtain ⟨t,ht⟩ := (sheets X w).cover _ hA
    exact (rowAt X r (.refl _) ht).mpr (hd _)

theorem avoidAt (w : Ω) (κ q : Cardinal.{u}) :
    w ∈ avoid X κ (ord (Set Ω) q) ↔
    ∀ (Y : Type u), #Y < q → ∀ d : Y → Rule κ I,
      ∃ a : Tuple X → Bits, ∀ j, ¬ ReadsFaces X κ (d j) a := by
  classical
  rw [avoid_eq,allAt]
  constructor
  · intro h L hl d
    by_contra! fail
    have hn := h _ (lengthAt w hl)
    obtain ⟨e⟩ : Nonempty ((#L).ord.ToType ≃ L) := Cardinal.eq.mp (mk_ord_toType _)
    apply hn
    apply (arraysAt X (ordinals w (#L).ord) κ).mpr
    refine ⟨d ∘ e,fun a => ?_⟩
    obtain ⟨j,hj⟩ := fail a
    exact ⟨e.symm j,by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hj⟩
  · intro h K hK u
    obtain ⟨o,ho,⟨r⟩⟩ := shortAt K hK
    obtain ⟨d,hd⟩ := (arraysAt X r κ).mp u
    obtain ⟨a,ha⟩ := h _ ho d
    obtain ⟨j,hj⟩ := hd a
    exact ha j hj

end IU1795.Full
