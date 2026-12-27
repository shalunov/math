import IU4102DirectedFormula
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


theorem removeLastRank (H : ZF V) {u v d b : V} (ov : ord v) (uv : u ∈ v)
    (bd : succ b d) (t : tail u v d) :
    ∃ j, succ j v ∧ tail u j b ∧ le u j := by
  obtain ⟨od,f,g,on',mon⟩ := t
  obtain ⟨j,bj⟩ := total g (succMem bd)
  obtain ⟨jv,ju⟩ := (typed g bj).2
  have oj := ordMember ov jv
  have uj := (compareOrd H (ordMember ov uv) oj).resolve_right ju
  refine ⟨j,?_,restrictTail H ov od g on' mon bj,uj⟩
  intro r
  constructor
  · intro rv
    by_cases ru : r ∈ u
    · exact .inl (subOfLe oj uj r ru)
    obtain ⟨i,ir⟩ := on' r rv ru
    rcases (bd i).mp (typed g ir).1 with ib|rfl
    · exact .inl ((mon i b r j ir bj).mp ib)
    · exact .inr (unique g ir bj)
  · rintro (rj|rfl)
    · exact ov.1 j jv r rj
    · exact jv

theorem FixedDiagram.raiseLength (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O I z o d e : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (n : PairNumbering w I z o) (de : succ d e) (ih : DirectedLength a C E X B R d) :
    DirectedLength a C E X B R e := by
  intro u v uv va t
  have ov := leOrd ha va
  have ea := leTrans ha (lengthLe H ov t) va
  obtain ⟨i,iv,td,ui⟩ := removeLastRank H ov uv de t
  have ia := subOfLe ha va i (succMem iv)
  rcases ui with ui|rfl
  · obtain ⟨b,j,f,bd,sj,uj,dp⟩ := ih u i ui (.inl ia) td
    obtain ⟨g,dg⟩ := h.directedSuccessor H hw ha lad tw ia sj uj ea bd de n dp
    exact ⟨d,i,g,de,iv,.inl ui,dg⟩
  · have zv := reverseTail (show sub u u from fun _ p => p) td
    obtain ⟨g,dg⟩ := h.directedStart H hw ha lad tw ia zv de ea
    exact ⟨d,u,g,de,iv,.inr rfl,dg⟩

/-- Internal induction over the model's own omega. The starting cut may
be transfinite, including a nonzero limit. Both directed tests hold on
the very same witness map for each entire finite interval. -/
theorem FixedDiagram.finiteDirected (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ad : AD w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q) :
    ∀ d, d ∈ w → DirectedLength a C E X B R d := by
  obtain ⟨I,z,o,n⟩ := pairNumberingExists H hw ad
  refine stepInduction H hw (DirectedLength a C E X B R) (directedLengthF 1 2 3 4 5 6 0)
    (push a (push C (push E (push X (push B fun _ => R)))))
    (by intro; simp only [directedLengthS,push]) ?_
    (fun _ _ _ _ de ih => h.raiseLength H hw ha lad tw n de ih)
  intro d _ zd u v uv _ t
  exact (strictTailPositive H uv t zd).elim

theorem FixedDiagram.finitePlacement (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O u v d : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ad : AD w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (uv : u ∈ v) (va : le v a) (t : tail u v d) (dw : d ∈ w) :
    RelativePlacing X R C E u v d := by
  obtain ⟨b,j,f,bd,jv,_,dp⟩ := h.finiteDirected H hw ad ha lad tw d dw u v uv va t
  exact h.directedLower H ha tw (leTrans ha (lengthLe H (leOrd ha va) t) va) bd jv va dp

theorem FixedDiagram.finiteAttainment (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O u v d : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ad : AD w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (uv : u ∈ v) (va : le v a) (t : tail u v d) (dw : d ∈ w) :
    ∃ D, cls (el X) (meet R u) D ∧ emb (row Q d) (cls (el D) (meet R v)) :=
  h.attainFromPlacement H ha lad tw uv va t (h.finitePlacement H hw ad ha lad tw uv va t dw)

end IU4102.Native
