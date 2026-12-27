import K8111Rows

/-! One relative model for all coded boards, including the exact
inner payload and both directions of play as choices of side. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M I : Model.{u}}
set_option maxHeartbeats 1700000
set_option maxRecDepth 4300

namespace Packed
variable {E : Inclusion I M} {p : Real M} {G H F W : M.obj}
variable {K J : I.obj} {k a : N M}

theorem Copies.rowAt (c : Copies E G K J) (i : N M) :
    ∃ n : N I, E.num n = i ∧ E.real (entry I K n) = entry M G i := by
  obtain ⟨n,rfl⟩ := E.onto i
  exact ⟨n,rfl,c.aligned n⟩

theorem Copies.game (c : Copies E G K J) (s : BoardSequence M F p G H)
    (w : Board M F k a W) :
    ∃ (n : N I) (U : I.obj), E.num n = cp k a ∧
      E.real (entry I K n) = entry M G (cp k a) ∧
      IsPayoff I U ∧ IU8111DC.Reads (entry I K n) (WinSet I U) ∧
      (∀ x, (plays I).test (read I (read I J n.v) (nilW I).v) x ↔ WinSet I U x) ∧
      ∀ side, Wins I U side → Wins M W side := by
  obtain ⟨n,h,e⟩ := c.rowAt (cp k a)
  have b : IU8111DC.Reads (E.real (entry I K n)) (WinSet M W) := by
    rw [e]
    exact ((s.2.2.2 k a).2 W w).1
  obtain ⟨U,d,v,t⟩ := E.inner_game b
  refine ⟨n,U,h,e,d,v,fun x => ?_,t⟩
  rw [value_eq _ _ (c.well n) (c.evaluated n),column_test]
  exact (v.2 x).symm

end Packed

/-- The canonical construction, retaining the parameter, the hierarchy
identification, and one pair of internal sequences for the entire family. -/
theorem board_family_in_relative_model (M : Model.{u}) (dc : DC M) (F : M.obj)
    (b : BorelIncidence M F) (t : Sections M F) :
    ∃ (p : Real M) (G H : M.obj),
      let I := Packed.relative p
      let E := Packed.inclusion p
      BoardSequence M F p G H ∧
      ∃ (A : I.obj) (u : Real I) (K J : I.obj),
        Packed.Origin E p A ∧ E.real u = p ∧ Packed.Copies E G K J ∧
        ∀ k a W, Board M F k a W →
          ∃ (n : N I) (U : I.obj), E.num n = cp k a ∧
            E.real (entry I K n) = entry M G (cp k a) ∧
            IsPayoff I U ∧ IU8111DC.Reads (entry I K n) (WinSet I U) ∧
            (∀ x, (plays I).test (read I (read I J n.v) (nilW I).v) x ↔ WinSet I U x) ∧
            ∀ side, Wins I U side → Wins M W side := by
  obtain ⟨p,G,H,s⟩ := simultaneous_boards dc b t
  obtain ⟨A,u,h,e,_⟩ := Packed.relative_parameter p
  obtain ⟨K,J,c⟩ := Packed.copies (Packed.inclusion p) e s
  exact ⟨p,G,H,s,A,u,K,J,h,e,c,fun _ _ _ w => c.game s w⟩

/-- Scoped §8.11.1 ZF+DC producer. A winning strategy remains an
input to the last implication, for either side. -/
theorem boards_in_relative_model (M : Model.{u}) (dc : DC M) (F : M.obj)
    (b : BorelIncidence M F) (t : Sections M F) :
    ∃ (I : Model.{u}) (E : Inclusion I M) (p : Real M) (G H : M.obj),
      BoardSequence M F p G H ∧ Brief824.Relative.choice I.toSets ∧
      (∀ i : N M, ∃ r : Real I, E.real r = entry M G i) ∧
      ∀ k a W, Board M F k a W → ∃ (r : Real I) (U : I.obj),
        E.real r = entry M G (cp k a) ∧ IsPayoff I U ∧
        IU8111DC.Reads r (WinSet I U) ∧ ∀ side, Wins I U side → Wins M W side := by
  obtain ⟨p,G,H,s,A,u,K,J,h,_,c,f⟩ := board_family_in_relative_model M dc F b t
  refine ⟨Packed.relative p,Packed.inclusion p,p,G,H,s,h.zfc.2,?_,?_⟩
  · intro i
    obtain ⟨n,_,v⟩ := c.rowAt i
    exact ⟨entry _ K n,v⟩
  intro k a W w
  obtain ⟨n,U,_,d,v,r,_,z⟩ := f k a W w
  exact ⟨entry _ K n,U,d,v,r,z⟩

end IU8111DC
