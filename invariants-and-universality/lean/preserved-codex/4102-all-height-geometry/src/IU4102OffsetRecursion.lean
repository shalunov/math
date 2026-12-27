import IU4102OffsetLaw
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def OffsetStage (w a Z L W C E A G K P B u z N I m₀ i T c : V) : Prop :=
  (i ∉ a ∧ c = i) ∨ (i ∈ a ∧ ∃ d, tail u i d ∧ SlotMap w Z C d c ∧ Aligned B E i d c ∧
    OffsetLaw w Z L W C A G K P B u z N I m₀ i T d c)

def offsetStageF (w a Z L W C E A G K P B u z N I m₀ i T c : Nat) : F :=
  alt (both (.imp (.mem i a) .bot) (.eq c i)) <| both (.mem i a) <|
    ex <| both (tailF (u+1) (i+1) 0) <| both (slotMapF (w+1) (Z+1) (C+1) 0 (c+1)) <|
    both (alignedF (B+1) (E+1) (i+1) 0 (c+1))
      (offsetLawF (w+1) (Z+1) (L+1) (W+1) (C+1) (A+1) (G+1) (K+1) (P+1) (B+1) (u+1)
        (z+1) (N+1) (I+1) (m₀+1) (i+1) (T+1) 0 (c+1))

theorem offsetStageS (s : Nat → V) (w a Z L W C E A G K P B u z N I m₀ i T c : Nat) :
    sat (offsetStageF w a Z L W C E A G K P B u z N I m₀ i T c) s ↔
      OffsetStage (s w) (s a) (s Z) (s L) (s W) (s C) (s E) (s A) (s G) (s K) (s P) (s B) (s u) (s z) (s N) (s I) (s m₀) (s i) (s T) (s c) := by
  simp only [offsetStageF,OffsetStage,orS,andS,sat,Not,exS,tailS,slotMapS,alignedS,offsetLawS,push]

def offsetProgram : F := offsetStageF 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 1 2 0

def offsetEnvironment (w a Z L W C E A G K P B u z N I m₀ : V) : Nat → V :=
  push w (push a (push Z (push L (push W (push C (push E (push A (push G (push K (push P (push B (push u (push z (push N (push I (fun _ => m₀))))))))))))))))

theorem offsetProgramS (w a Z L W C E A G K P B u z N I m₀ i T c : V) :
    FuncStep offsetProgram (offsetEnvironment w a Z L W C E A G K P B u z N I m₀) i T c ↔
      OffsetStage w a Z L W C E A G K P B u z N I m₀ i T c := by
  simp only [FuncStep,offsetProgram,offsetEnvironment,offsetStageS,push]

theorem offsetInvariant {w a Z L W C E A G K P B u z N I m₀ i T : V}
    (ha : ord a) (ia : le i a)
    (rec' : RecGraph offsetProgram (offsetEnvironment w a Z L W C E A G K P B u z N I m₀) i T) :
    OffsetHistory w Z C B E u i T := by
  refine ⟨rec'.1,?_⟩
  intro r m rm
  have ri := (typed rec'.1 rm).1
  obtain ⟨R,_,step⟩ := rec'.2 r m ri rm
  rcases (offsetProgramS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp step with
    ⟨no,_⟩|⟨_,b,tb,gm,em,_⟩
  · exact (no (subOfLe ha ia r ri)).elim
  · exact ⟨b,tb,gm,em⟩

theorem FixedDiagram.offsetHistory (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O Z u : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ad : AD w) (ha : ord a) (cnt : emb (el a) (el w))
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (ua : u ∈ a) (cl : cls (el X) (meet R u) Z) :
    ∃ T, OffsetHistory w Z C B E u a T := by
  obtain ⟨N,I,names⟩ := h.oldNames H hw ha lad tw ua cl
  obtain ⟨z,zw,zz⟩ := hw.1.1
  have za : le z a := .inl (emptyBelow H zz ha (fun v => v u ua))
  have zx := classMembers cl
  obtain ⟨D₀,d₀,ed⟩ := cl
  obtain ⟨m₀,gm,em⟩ := h.alignAtZero H hw ad ha cnt lad tw ua zz za
    ⟨D₀,d₀,fun D dz => (ed D).mp dz⟩
  have tot : RecTotal offsetProgram (offsetEnvironment w a Z L W C E A G K P B u z N I m₀) a := by
    intro i T le' rec'
    have hist := offsetInvariant ha le' rec'
    by_cases ia : i ∈ a
    · obtain ⟨d,td⟩ := tailExists H u (ordMember ha ia)
      obtain ⟨c,gc,ec,eq⟩ := h.toFixedBank.offsetLawTotal H hw ha lad tw names zx zw zz gm em hist ia td
      refine ⟨c,fun v => ?_⟩
      rw [offsetProgramS]
      refine ⟨?_,fun e => .inr ⟨ia,d,td,e.symm ▸ gc,e.symm ▸ ec,e.symm ▸ (eq c gc).mpr rfl⟩⟩
      rintro (⟨no,_⟩|⟨_,b,tb,gv,_,st⟩)
      · exact (no ia).elim
      · have e := tailUnique H tb td
        subst b
        exact (eq v gv).mp st
    · exact ⟨i,fun v => by simp only [offsetProgramS,OffsetStage,ia,not_false_eq_true,
        true_and,false_and,or_false]⟩
  obtain ⟨T,run⟩ := internalFunctionalRecursion H ha tot a (.inr rfl)
  exact ⟨T,offsetInvariant ha (.inr rfl) run⟩

end IU4102.Native
