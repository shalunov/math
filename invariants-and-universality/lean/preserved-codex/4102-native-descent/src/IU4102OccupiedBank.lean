import IU4102CodeLift
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- One actual internal graph giving the occupied code at *every* stage,
including the top. This is stronger than pointwise nonemptiness and
does not collect arbitrary chosen witnesses. -/
theorem occupiedBank (H : ZF V) {w a L C E Q : V} (hw : omega w) (ha : ord a)
    (lad : ladder w a L) (t : tower w a L C E Q) :
    ∃ A, graph A (fun i => le i a) (fun _ => True) ∧
      ∀ i x, val A i x → row C i x := by
  obtain ⟨z,_,vz⟩ := hw.1.1
  obtain ⟨b,hb⟩ := adjunction H a a
  have ob := succOrd ha hb
  let s : Nat → V := push w (push L fun _ => z)
  have tot : RecTotal chosenProgram s b :=
    chosenTotal H (a := b) (L := L) (z := z)
      (by
        have b' : ∀ i, lim i → le i b → le i a := by
          intro i il h
          rcases h with h|h
          · exact (hb i).mp h
          · exact (il.2 ⟨a,h.symm ▸ hb⟩).elim
        have eq : (fun i => le i a ∧ lim i) = (fun i => le i b ∧ lim i) :=
          funext fun i => propext ⟨fun ⟨ia,il⟩ =>
            ⟨.inl ((hb i).mpr ia),il⟩,fun ⟨ib,il⟩ => ⟨b' i il ib,il⟩⟩
        exact ⟨eq ▸ lad.1,lad.2⟩)
      (fun _ h => h) (.inr rfl)
  obtain ⟨A,hA⟩ := internalFunctionalRecursion H ob tot b (.inr rfl)
  have dom : el b = (fun i => le i a) := funext fun i => propext (hb i)
  refine ⟨A,dom ▸ hA.1,?_⟩
  let bad := fun i : V => ∃ x, val A i x ∧ ¬ row C i x
  obtain ⟨D,eD⟩ := sep H b bad
    (ex (both (valF 2 1 0) (.imp (rowF 3 1 0) .bot))) (push A fun _ => C)
    (by intro; simp only [bad,exS,andS,valS,rowS,sat,push,Not])
  have good : void D := by
    apply Classical.byContradiction
    intro bd
    obtain ⟨i,di,m⟩ := H.2.1 D bd
    obtain ⟨ib,x,ix,no⟩ := (eD i).mp di
    obtain ⟨r,rA,st⟩ := hA.2 i x ib ix
    apply no
    refine chosenTyped H lad t vz ((hb i).mp ib) (recRestrict ob ib hA rA).1
      ((chosenProgramRead s i r x).mp st) ?_
    intro j y ji jy
    apply Classical.byContradiction
    intro no'
    exact m j ji ((eD j).mpr ⟨ob.1 i ib j ji,y,((valPast rA).mp jy).2,no'⟩)
  intro i x ix
  exact Classical.byContradiction (fun no => good i ((eD i).mpr ⟨(typed hA.1 ix).1,x,ix,no⟩))

end IU4102.Native
