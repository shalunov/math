import O8111Determined

/-! The existing relative model is shared by all indices. A decision
is asserted only at an index whose actual inner payoff is open. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {a b c : Γ → M.obj}
variable {O U G X α β : M.obj} {x y n d : N M} {p q : Plays M}

variable {I : Model.{u}} {W : M.obj} {V : I.obj}

theorem transfer_open (lift : ∀ side, Wins I V side → Wins M W side)
    (o : (plays I).IsOpen (WinSet I V)) :
    (Wins I V True ∧ Wins M W True) ∨ (Wins I V False ∧ Wins M W False) := by
  rcases isOpen_board_determined I V o with h|h
  · exact .inl ⟨h,lift True h⟩
  exact .inr ⟨h,lift False h⟩

theorem relative_open_family (M : Model.{u}) (dc : DC M) (F : M.obj)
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
            ((plays I).IsOpen (WinSet I U) →
              (Wins I U True ∧ Wins M W True) ∨ (Wins I U False ∧ Wins M W False)) := by
  obtain ⟨p,G,H,s,A,u,K,J,h,e,c,f⟩ := board_family_in_relative_model M dc F b t
  refine ⟨p,G,H,s,A,u,K,J,h,e,c,fun k a W w => ?_⟩
  obtain ⟨n,U,l,r,v,d,g,z⟩ := f k a W w
  exact ⟨n,U,l,r,v,d,g,transfer_open z⟩

theorem relative_open_boards (M : Model.{u}) (dc : DC M) (F : M.obj)
    (b : BorelIncidence M F) (t : Sections M F) :
    ∃ (I : Model.{u}) (E : Inclusion I M) (p : Real M) (G H : M.obj),
      BoardSequence M F p G H ∧ Brief824.Relative.choice I.toSets ∧
      (∀ i : N M, ∃ r : Real I, E.real r = entry M G i) ∧
      ∀ k a W, Board M F k a W → ∃ (r : Real I) (U : I.obj),
        E.real r = entry M G (cp k a) ∧ IsPayoff I U ∧
        IU8111DC.Reads r (WinSet I U) ∧
        (∀ O, OpenHit I U O → Wins M W True ∨ Wins M W False) := by
  obtain ⟨I,E,p,G,H,s,h,e,c⟩ := boards_in_relative_model M dc F b t
  refine ⟨I,E,p,G,H,s,h,e,fun k a W w => ?_⟩
  obtain ⟨r,U,i,v,d,z⟩ := c k a W w
  refine ⟨r,U,i,v,d,fun O o => ?_⟩
  exact (open_board_determined I U O o).imp (z True) (z False)

end IU8111DC
