import MartinLR.Grid.Program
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

variable {o' : Fn M}

theorem Copies.good (u : Ready o P f g) (u' : Ready o' P f' g')
    (h : P.Good f g p k j s)
    (v : Copies f g f' g' (sizeAt f (P.point f g p k j))) (l : s ≤ t) :
    P.Good f' g' p k j t := by
  obtain ⟨a,b,c,d,z⟩ := h
  have eqn {i} := v.atPoint u u' (p':=p) (i:=i) c (fun _ _ => rfl)
  have lgt := v.length c.2.1
  unfold Good
  simp only [←eqn (refl _),←lgt]
  refine ⟨ll a l,ll b l,v.carries u u' c,v.shape u u' c d,fun i r => ?_⟩
  rw [←eqn (le_of_lt r),←v.length (c.2.2 _ r).1]
  exact z i r

theorem Pass.shorter (h : P.Pass f g p k j s) (l : i ≤ j) :
    P.Pass f g p k i s :=
  ⟨h.1,llt l h.2.1,h.2.2.1,fun _ t => h.2.2.2 _ (ltS.mpr (ll (ltS.mp t) l))⟩

abbrev answers (P : Engine M) (X : Real M) (s) := P.query (Cyl X s)
abbrev supports (P : Engine M) (X : Real M) (s) := source P.descriptions (Cyl X s)
abbrev lengthAt (P : Engine M) (X : Real M) (s p k j) :=
  sizeAt (P.answers X s) (P.point (P.answers X s) (P.supports X s) p k j)

theorem Effective.copyAt (u : Effective P w e)
    (h : P.Pass (P.answers X s) (P.supports X s) p k j s)
    (l : s ≤ t) (a : Agree X Y (P.lengthAt X s p k j)) :
    P.Pass (P.answers Y t) (P.supports Y t) p k j t ∧
    P.answer (P.answers X s) (P.supports X s) p k j =
      P.answer (P.answers Y t) (P.supports Y t) p k j := by
  obtain ⟨v,_,z,_,len⟩ := h.2.2.2 _ (next j)
  have q := u.copies a (ll v l) s v
  refine ⟨⟨tll h.1 l,tll h.2.1 l,h.2.2.1,fun i r => ?_⟩,
    q.answer_same (u.ready _) (u.ready _) z⟩
  have d := h.2.2.2 i r
  have b : P.lengthAt X s p k i ≤ P.lengthAt X s p k j := by
    rcases ltS.mp r with rfl|g
    · exact refl _
    exact len i g
  exact Copies.good (u.ready _) (u.ready _) d (u.copies (a.mono b) (ll d.1 l) s d.1) l

theorem Effective.repeats (u : Effective P w e)
    (h : Reader.present (Reader.read P.reader X k s p j)) (l : s ≤ t)
    (a : Agree X Y (P.lengthAt X s p k j)) :
    Reader.read P.reader X k s p j = Reader.read P.reader Y k t p j := by
  obtain ⟨b,d⟩ := u.copyAt ((present _ _ _ _ _ _).mp h) l a
  rw [answerEq h,answerEq ((present _ _ _ _ _ _).mpr b)]
  exact d

theorem Effective.progress (u : Effective P w e)
    (h : Reader.present (Reader.read P.reader X k s p j)) (l : s ≤ t) (b : i ≤ j) :
    Reader.read P.reader X k t p i = Reader.read P.reader X k s p i :=
  (u.repeats ((present _ _ _ _ _ _).mpr (((present _ _ _ _ _ _).mp h).shorter b))
    l (fun _ _ => rfl)).symm

theorem Effective.locality (u : Effective P w e)
    (h : Reader.present (Reader.read P.reader X k s p j))
    (a : Agree X Y (Reader.len (Reader.read P.reader X k s p j))) :
    Reader.read P.reader X k s p j = Reader.read P.reader Y k s p j := by
  rw [answerEq h] at a
  simp only [Reader.len,answer,hi_cp,lo_cp] at a
  exact u.repeats h (refl _) a
end Engine
end Schedule.Replay
end MartinLR.Grid
