import StemSuccessor
/-! A literal membership-language formula for a roster. An empty range
requires an empty graph. Otherwise its domain is the whole internal omega. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension IU11121.Forcing.Syntax
open IU13B2.Dyadic.StemCode
namespace IU13B2.Dyadic.FixLabels
variable {V : ZFCModel.{0}}

variable {D R : V.obj}

def Rows (V : ZFCModel.{0}) (o D R : V.obj) :=
  (∀ t, V.mem t R → ∃ i y, V.mem i o ∧ V.mem y D ∧ t = V.ordered i y) ∧
  (∀ i x y, V.atPair R i x → V.atPair R i y → x = y) ∧
  (∀ x, V.mem x D → ∀ i, V.mem i o → ∃ y, V.mem y D ∧ V.atPair R i y) ∧
  ∀ x, V.mem x D ↔ ∃ i, V.mem i o ∧ V.atPair R i x

theorem rows_iff : Rows V V.omega D R ↔ Roster V D R := by
  constructor
  · rintro ⟨typed,unique,total,range⟩
    by_cases h : ∃ x, V.mem x D
    · obtain ⟨x,hx⟩ := h
      have a : V.Rel V.omega D R (V.atPair R) := ⟨typed,fun _ _ _ _ => Iff.rfl⟩
      have m : V.Map R V.omega D := by
        refine (a.map ?_).1
        intro i hi
        obtain ⟨y,hy,e⟩ := total _ hx _ hi
        exact ⟨y,hy,e,fun z _ v => unique _ _ _ v e⟩
      refine .inr ⟨m,?_⟩
      intro y hy
      obtain ⟨i,hi,p⟩ := (range _).mp hy
      exact ⟨_,hi,map_at m p⟩
    · refine .inl ⟨V.laws.ext _ _ (fun x =>
        ⟨fun b => (h ⟨x,b⟩).elim,fun b => (V.laws.empty_spec _ b).elim⟩),?_⟩
      apply V.laws.ext
      intro t
      refine ⟨?_,fun b => (V.laws.empty_spec _ b).elim⟩
      intro ht
      obtain ⟨_,y,_,hy,_⟩ := typed _ ht
      exact (h ⟨_,hy⟩).elim
  · intro a
    refine ⟨(a.pairs (Q := D) (fun _ h => h)).1,fun _ _ _ h k => a.unique h k,?_,a.range_eq⟩
    intro x hx i hi
    rcases a with ⟨rfl,_⟩ | ⟨m,_⟩
    · exact (V.laws.empty_spec _ hx).elim
    exact ⟨_,m.2 _ hi⟩

def rowsF (o D R : ℕ) : Formula :=
  both (.all (.imp (.mem 0 (R+1))
    (ex (ex (both (.mem 1 (o+3)) (both (.mem 0 (D+3)) (ordered 1 0 2)))))))
  (both (.all (.all (.all (.imp (entry (R+3) 2 1) (.imp (entry (R+3) 2 0) (.eq 1 0))))))
  (both (.all (.imp (.mem 0 (D+1)) (.all (.imp (.mem 0 (o+2))
    (ex (both (.mem 0 (D+3)) (entry (R+3) 1 0)))))))
    (.all (iffF (.mem 0 (D+1)) (ex (both (.mem 0 (o+2)) (entry (R+2) 0 1)))))))

theorem holds_rows (V : ZFCModel.{0}) (s : ℕ → V.obj) (o D R : ℕ) :
    (rowsF o D R).holds V.mem s ↔ Rows V (s o) (s D) (s R) := by
  simp only [rowsF,Rows,holds_both,holds_ex,holds_iff,holds_ordered V.toSets _ V.laws,
    holds_entry V.toSets _ V.laws,Formula.holds,push]

end IU13B2.Dyadic.FixLabels
