import G8111Restriction

/-! The original open-board base case and same-side descent in the one common relative model. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {C : Ctx M Γ}
variable {a b c d : Γ → M.obj} {i j : Γ → N M}
variable {A B X Y Z f g h p s x y : M.obj} {n m k : N M}
variable {T U R : Tree M} {r : Prop} {q t : M.obj}


theorem ordinary_open (M : Model.{u}) (W : M.obj) (o : (plays M).IsOpen (WinSet M W)) :
    HasWin (ordinary M) (board M W) True ∨ HasWin (ordinary M) (board M W) False := by
  rw [board_wins_iff,board_wins_iff]
  exact isOpen_board_determined M W o

theorem covered_strategy (c : Cover T (ordinary M)) (W : M.obj)
    (v : Winning T (preimage c (board M W)) r s) :
    Inside (decode M r (c.forward r s)) ∧
      ∀ w, ¬ counter W r (decode M r (c.forward r s)) w := by
  have h := descend (preimage_matched c _) v
  have a := decode_spec h.1
  exact ⟨a.1,(a.winning W).mp h⟩

theorem relative_cover_transfer (M : Model.{u}) (dc : DC M) (F : M.obj)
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
            ∀ (S : Tree I) (c : Cover S (ordinary I)) (r : Prop) (s : I.obj),
              Winning S (preimage c (board I U)) r s →
                IU823FO.Wins I U r ∧ IU823FO.Wins M W r := by
  obtain ⟨p,G,H,e,A,u,K,J,o,x,v,f⟩ := board_family_in_relative_model M dc F b t
  refine ⟨p,G,H,e,A,u,K,J,o,x,v,fun k a W h => ?_⟩
  obtain ⟨n,U,i,j,q,w,g,l⟩ := f k a W h
  refine ⟨n,U,i,j,q,w,g,fun _ c r s y => ?_⟩
  have d := covered_board_wins c U (r:=r) ⟨s,y⟩
  exact ⟨d,l _ d⟩

end IU8111DC.TreeGame
