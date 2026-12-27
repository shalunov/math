import BridgeFamily824
import I8111Read
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU823FO IU821FO IU8111
namespace Brief824.Degree
universe u
variable {M : Model.{u}} (h : ZF M.toSets) {s : Fn M}
variable {Γ : Type u} {C : Ctx M Γ} {x : Γ → M.obj} {a : Γ → Real M}

/-- The position of this player's move in the binary play. -/
noncomputable def playerIndex (side : Bool) (i : N M) : N M :=
  if side then ev i else S (ev i)

noncomputable def otherStream (side : Bool) (r : Real M) : Fn M :=
  fun i => bit r (playerIndex (!side) i)

theorem otherStreamD (side : Bool) (v : RV C a) :
    FnV C (fun t => otherStream side (a t)) := by
  let i := Num.norm (V.last C)
  cases side
  · exact bitD v.up (i.add i)
  · exact bitD v.up (i.add i).s

theorem otherStream_inside (side : Bool) (r : Real M) : Inside (otherStream side r) :=
  (otherStreamD (C:=base M) side (RV.const r)).internal M.empty

/-- Reconstruct all previous natural moves, including hidden parts of the
player's own replies. The opponent's natural moves are always zero or one. -/
noncomputable def ownStream (side : Bool) (s : Fn M) (a : Real M) : Fn M :=
  if side then runI s (otherStream side a) else runII s (otherStream side a)

theorem ownStreamD (side : Bool) (hs : Inside s) (v : RV C a) :
    FnV C (fun t => ownStream side s (a t)) := by
  cases side
  · exact runIID hs (otherStreamD false v)
  · exact runID hs (otherStreamD true v)

theorem ownStream_inside (side : Bool) (hs : Inside s) (a : Real M) :
    Inside (ownStream side s a) :=
  (ownStreamD (C:=base M) side hs (RV.const a)).internal M.empty

theorem ownStream_causal (side : Bool) (hs : Inside s) {a b : Real M} {n : N M}
    (e : Agree a b (playerIndex side n)) :
    ownStream side s a n = ownStream side s b n := by
  cases side
  · apply II_causal hs (otherStream_inside false a) (otherStream_inside false b)
    intro i l
    rcases ltS.mp l with rfl|r
    · exact e _ (IU823FO.next (ev i))
    exact e _ (IU823FO.trans (IU823FO.next (ev i)) (IU823FO.trans (evlt r) (IU823FO.next (ev n))))
  · apply I_causal hs (otherStream_inside true a) (otherStream_inside true b)
    exact fun i l => e _ (evlt l)

noncomputable def bitRound (M : Model.{u}) (t : M.obj) :=
  lo (div2 (pick 0 (wordLength (M:=M) t)))

theorem bitRoundD (v : V C x) : Num C (fun y => bitRound M (x y)) := by
  have a : Inside (M:=M) div2 := (compDiv (M:=M) (fun _ => 0)).1
  exact ((FnV.fixed a).call (Num.pick (r:=fun y => wordLength (M:=M) (x y))
    (wordLengthD v.up (Num.norm (V.last C))))).lo

include h in
theorem bitRound_spec (side : Bool) {t : M.obj} {n : N M}
    (m : M.Map t (playerIndex side n).v M.two) : bitRound M t = n := by
  have d := length_map_iff h (n:=playerIndex side n) m
  rw [bitRound,pick_spec (p:=wordLength (M:=M) t) ((d _).mpr rfl)
    (fun _ u => ((d _).mp u).symm)]
  cases side <;> simp [playerIndex,div_even,div_odd]

noncomputable def strategyAction (side : Bool) (s : Fn M) (t : M.obj) :=
  bool (ownStream side s (streamReal M t) (bitRound M t))

theorem strategyActionD (side : Bool) (hs : Inside s) (v : V C x) :
    Num C (fun y => strategyAction side s (x y)) :=
  ((ownStreamD side hs (streamRealD v)).call (bitRoundD v)).bool

theorem strategyAction_range (side : Bool) (s : Fn M) (t : M.obj) :
    M.mem (strategyAction side s t).v M.two := by
  change strategyAction side s t < S 1
  apply ltS.mpr
  unfold strategyAction IU823FO.bool
  split
  · exact zle _
  · exact IU823FO.refl _
end Brief824.Degree
