import IU4102OffsetOldNames
import IU4102OffsetNext
import IU4102OffsetLimit
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def OffsetLaw (w Z L W C A G K P B u z N I m₀ i T d c : V) : Prop :=
  (i ∈ u ∧ NamedSlots B N I i c) ∨ (i = u ∧ c = m₀) ∨
    (u ∈ i ∧ ((∃ b, succ b d ∧ OffsetNext w Z L C A G K P u i T b c) ∨
      (lim d ∧ OffsetLimit w L W A u i T d z c)))

def offsetLawF (w Z L W C A G K P B u z N I m₀ i T d c : Nat) : F :=
  alt (both (.mem i u) (namedSlotsF B N I i c)) <| alt (both (.eq i u) (.eq c m₀)) <|
    both (.mem u i) <| alt (ex (both (succF 0 (d+1))
      (offsetNextF (w+1) (Z+1) (L+1) (C+1) (A+1) (G+1) (K+1) (P+1) (u+1) (i+1) (T+1) 0 (c+1))))
      (both (limF d) (offsetLimitF w L W A u i T d z c))

theorem offsetLawS (s : Nat → V) (w Z L W C A G K P B u z N I m₀ i T d c : Nat) :
    sat (offsetLawF w Z L W C A G K P B u z N I m₀ i T d c) s ↔
      OffsetLaw (s w) (s Z) (s L) (s W) (s C) (s A) (s G) (s K) (s P) (s B) (s u) (s z) (s N) (s I) (s m₀) (s i) (s T) (s d) (s c) := by
  simp only [offsetLawF,OffsetLaw,orS,andS,sat,namedSlotsS,exS,succS,offsetNextS,limS,offsetLimitS,push]

theorem FixedBank.offsetLawTotal (H : ZF V)
    {w a L W C E Q P A G K M X B Z u z N I m₀ i T d : V}
    (h : FixedBank w a L C E W P A G K M X B)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (names : OldNames w a C E B Z u N I) (zx : sub Z X) (zw : z ∈ w) (zz : void z)
    (gm : SlotMap w Z C z m₀) (em : Aligned B E u z m₀)
    (hist : OffsetHistory w Z C B E u i T) (ia : i ∈ a) (td : tail u i d) :
    ∃ c, SlotMap w Z C d c ∧ Aligned B E i d c ∧
      ∀ c', SlotMap w Z C d c' →
        (OffsetLaw w Z L W C A G K P B u z N I m₀ i T d c' ↔ c' = c) := by
  have oi := ordMember ha ia
  have ou := ordMember ha names.below
  rcases compareOrd H oi ou with (iu|e)|ui
  · have ne : i ≠ u := fun e => noSelfMem H u (e ▸ iu)
    have no : u ∉ i := fun ui => noSelfMem H i (oi.1 u ui i iu)
    obtain ⟨c,gc,ec,eq⟩ := h.nameOldSlots H ha lad tw names iu td
    refine ⟨c,gc,ec,fun c' gc' => ?_⟩
    simp only [OffsetLaw,iu,ne,no,true_and,false_and,or_false,eq c' gc']
  · subst i
    have ed := emptyEq H (reverseTail (fun _ e => e) td) zz
    subst d
    refine ⟨m₀,gm,em,fun c' _ => ?_⟩
    simp only [OffsetLaw,noSelfMem H u,true_and,false_and,false_or,or_false]
  · have ne : i ≠ u := fun e => noSelfMem H u (e ▸ ui)
    have no : i ∉ u := fun iu => noSelfMem H u (ou.1 i iu u ui)
    by_cases succ' : ∃ b, succ b d
    · obtain ⟨b,bd⟩ := succ'
      obtain ⟨c,gc,ec,eq⟩ := h.translateNext H hw ha lad tw hist zx ia ui td bd
      refine ⟨c,gc,ec,fun c' gc' => ?_⟩
      simp only [OffsetLaw,no,ne,ui,true_and,false_and,false_or]
      refine Iff.trans ?_ (eq c' gc')
      refine ⟨?_,fun e => .inl ⟨b,bd,e⟩⟩
      rintro (⟨b',bd',s⟩|⟨ld,_⟩)
      · exact (succUniq H bd' bd) ▸ s
      · exact (ld.2 ⟨b,bd⟩).elim
    · have ld : lim d := ⟨strictTailPositive H ui td,succ'⟩
      obtain ⟨c,gc,ec,eq⟩ := h.translateLimit H hw ha lad tw hist zx ia ui td ld zw
      refine ⟨c,gc,ec,fun c' gc' => ?_⟩
      simp only [OffsetLaw,no,ne,ui,true_and,false_and,false_or,ld]
      refine Iff.trans ?_ (eq c' gc')
      exact ⟨fun s => s.resolve_left (fun ⟨b,bd,_⟩ => succ' ⟨b,bd⟩),Or.inr⟩

end IU4102.Native
