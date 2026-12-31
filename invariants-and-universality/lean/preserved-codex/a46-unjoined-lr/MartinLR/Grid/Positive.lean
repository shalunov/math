import MartinLR.Grid.Witness
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 360000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

namespace Engine
variable {P : Engine M} {p' : N M} {f' g' : Fn M}

theorem wordDepth {v : N M} (a : aAt v < pow (dAt v)) : lo (wordAt v) = dAt v :=
  level_length (Observations.alphabetCodes _ _ a).1

theorem coherent (cfg : Effective P w e) (X : Real M) :
    Reader.Coherent (cfg.entries X) P.reader X := by
  refine ⟨fun _ _ _ _ h _ t _ l => cfg.progress h t l,?_⟩
  intro k s p j h
  obtain ⟨a,b,r,v⟩ := (present _ _ _ _ _ _).mp h
  obtain ⟨l,d,u,⟨m,z,o,r'⟩,_⟩ := v j (next _)
  rw [answerEq h]
  simp only [answer,Reader.parent,Reader.depth,Reader.word,lo_cp,hi_cp,wordDepth m]
  let y := P.event X s p k j
  refine ⟨a,b,d,fun i g => ?_,sample (wordAt y),⟨r.symm,?_⟩,?_⟩
  · rw [Clock.exponent_unique g (cfg.exponents k)];exact z
  · intro i t
    obtain ⟨o',q,v'⟩ := r' _ t
    have b' : P.Within (P.answers X s) (P.supports X s) p i (look p i) s :=
      ⟨fun x h => (u.up l).1 x (IU823FO.trans h t),(u.up l).1 _ t⟩
    exact ⟨_,q,s,p,rfl,⟨b',o'⟩,rfl,v'.symm⟩
  exact ⟨s,p,r,⟨u.up l,o⟩,rfl,(Observations.alphabetCodes _ _ m).2.symm⟩

/-- A single positive reader on every tape. History branches take the
zero-support return and prior siblings take the completed return.
Nothing here requires that the arbitrary input tape have a minimum. -/
theorem positive (cfg : Effective P w e) : Reader.Positive w P.reader :=
  ⟨cfg.program,fun X => ⟨_,coherent cfg X⟩,fun _ _ _ _ _ _ => cfg.locality⟩

structure Implements (P : Engine M) (K : Real M) (δ : Fn M) : Prop where
  dispatch : Dispatch K δ
  next : Search (tick δ (reserveOp K) 1) P.go
  terminal : Search (tick δ (reserveOp K) 0) P.endTree

theorem build (h : MartinLR.Hyp.Full K) (a : TLe K w) (c : TLe (Cut.table K) w)
    (v : Computes (IU823FO.bit w) g) (e : N M) :
    ∃ (P : Engine M) (δ : Fn M), P.descriptions = g ∧ Effective P w e ∧
    Computes (IU823FO.bit w) δ ∧ Implements P K δ ∧ Reader.Positive w P.reader := by
  obtain ⟨δ,l,u⟩ := Cut.tablePC h c
  obtain ⟨f,p,t⟩ := probe_program w e
  obtain ⟨r,b,x⟩ := exponentPC (IU823FO.bit w)
  obtain ⟨go,gc,gh⟩ := navigator h u l (reservePC a) 1
  obtain ⟨finish,fc,fh⟩ := navigator h u l (reservePC a) 0
  let P : Engine M := ⟨go,finish,r,f,g⟩
  have z : Effective P w e := ⟨gc,fc,b,p,v,t,x⟩
  exact ⟨P,δ,rfl,z,l,⟨u,gh,fh⟩,positive z⟩
end Engine
end Schedule.Replay
end MartinLR.Grid
