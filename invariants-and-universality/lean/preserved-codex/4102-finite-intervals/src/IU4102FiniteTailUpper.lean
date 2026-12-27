import IU4102RelativePrefix
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def ClassSpan (w a Z R C E B u d : V) : Prop :=
  ∀ v, le u v → le v a → tail u v d →
    RelativePrefix Z R C E v d ∧ ∀ r, le r v → r ∈ a → AlignedAt w Z C B E r d

def classSpanF (w a Z R C E B u d : Nat) : F :=
  .all <| .imp (alt (.mem (u+1) 0) (.eq (u+1) 0)) <|
    .imp (alt (.mem 0 (a+1)) (.eq 0 (a+1))) <| .imp (tailF (u+1) 0 (d+1)) <|
    both (relativePrefixF (Z+1) (R+1) (C+1) (E+1) 0 (d+1)) <|
    .all <| .imp (alt (.mem 0 1) (.eq 0 1)) <| .imp (.mem 0 (a+2)) <|
    ex (both (slotMapF (w+3) (Z+3) (C+3) (d+3) 0) (alignedF (B+3) (E+3) 1 (d+3) 0))

theorem classSpanS (s : Nat → V) (w a Z R C E B u d : Nat) :
    sat (classSpanF w a Z R C E B u d) s ↔
      ClassSpan (s w) (s a) (s Z) (s R) (s C) (s E) (s B) (s u) (s d) := by
  simp only [classSpanF,ClassSpan,AlignedAt,sat,orS,le,tailS,andS,relativePrefixS,exS,
    slotMapS,alignedS,push]

theorem FixedDiagram.initialSpan (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O Z u z : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ad : AD w) (ha : ord a) (cnt : emb (el a) (el w))
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (cls' : cls (el X) (meet R u) Z) (zz : void z) :
    ClassSpan w a Z R C E B u z := by
  intro v uv va td
  have vu : u = v := uv.resolve_left fun p => strictTailPositive H p td zz
  subst v
  have za := leTrans ha (lengthLe H (leOrd ha va) td) va
  obtain ⟨D₀,d₀,ed⟩ := cls'
  constructor
  · obtain ⟨x,zx⟩ := total h.defaults za
    obtain ⟨f,gf,ef⟩ := constantGraph (A := el Z) (B := row C z) H
      ⟨Z,fun _ => Iff.rfl⟩ (h.codes z x zx)
    have eq := h.equivalence (subOfLe ha va) (show sub X X from fun _ h => h)
    refine ⟨f,gf,?_⟩
    intro D U p q' dp uq
    obtain ⟨dz,hp⟩ := (ef D p).mp dp
    obtain ⟨uz,hq⟩ := (ef U q').mp uq
    obtain ⟨dx,md⟩ := (ed D).mp dz
    obtain ⟨ux,mu⟩ := (ed U).mp uz
    exact ⟨fun _ => (rankZeroEquality H tw za zz).mpr
      ⟨(typed gf dp).2,(typed gf uq).2,hp.trans hq.symm⟩,fun _ =>
        eq.2.2 D D₀ U dx d₀ ux (eq.2.1 D₀ D d₀ dx md) mu⟩
  · intro r ru ra
    exact h.alignAtZero H hw ad ha cnt lad tw ra zz za ⟨D₀,d₀,fun D dz =>
      ⟨((ed D).mp dz).1,fun k kr => ((ed D).mp dz).2 k (subOfLe (leOrd ha va) ru k kr)⟩⟩

theorem FixedDiagram.extendSpan (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O Z u b d : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (zx : sub Z X) (bd : succ b d) (ih : ClassSpan w a Z R C E B u b) :
    ClassSpan w a Z R C E B u d := by
  intro v uv va td
  have lt := uv.resolve_right fun e => by
    subst v
    exact reverseTail (fun _ e => e) td b (succMem bd)
  have ov := leOrd ha va
  have da := leTrans ha (lengthLe H ov td) va
  obtain ⟨j,ji,tb,uj⟩ := removeLastRank H ov lt bd td
  have ja := subOfLe ha va j (succMem ji)
  obtain ⟨prefix',all'⟩ := ih j uj (.inl ja) tb
  have prior (r : V) (rj : le r j) := all' r rj (rj.elim (ha.1 j ja r) (fun e => e.symm ▸ ja))
  refine ⟨h.extendPrefix H hw ha lad tw ja ji da bd zx prefix' (prior j (.inr rfl)),?_⟩
  intro r rv ra
  rcases rv with rv|rfl
  · exact AlignedAt.next H hw ha lad tw da bd (prior r ((ji r).mp rv))
  · exact h.toFixedBank.relativeStep H hw ha lad tw ra ji da bd zx prior

theorem FixedDiagram.finiteCoding (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O u v d : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ad : AD w) (ha : ord a) (cnt : emb (el a) (el w))
    (lad : ladder w a L) (tw : tower w a L C E Q)
    (uv : u ∈ v) (va : le v a) (td : tail u v d) (dw : d ∈ w) :
    RelativeCoding X R C E u v d := by
  intro Z cls'
  have induction' : ∀ b, b ∈ w → ClassSpan w a Z R C E B u b :=
    stepInduction H hw (ClassSpan w a Z R C E B u) (classSpanF 1 2 3 4 5 6 7 8 0)
      (push w (push a (push Z (push R (push C (push E (push B fun _ => u)))))))
      (by intro; simp only [classSpanS,push])
      (fun _ _ zz => h.initialSpan H hw ad ha cnt lad tw cls' zz)
      (fun _ _ _ _ bd ih => h.extendSpan H hw ha lad tw (classMembers cls') bd ih)
  exact (induction' d dw v (.inl uv) va td).1

end IU4102.Native
