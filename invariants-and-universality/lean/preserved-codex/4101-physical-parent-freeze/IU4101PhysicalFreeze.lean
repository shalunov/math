import IU4101LimitMessages
import IU4101SingleTreeDock
import IU4102TreeCoherence

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101TwoSortStage IU4101ActualRankQueries IU4101RawPayload
open IU4101LimitMarkerDigits IU4101LimitLocation IU4101SingleMatching IU4101SingleTreeDock IU4102.Native Classical
noncomputable section
namespace IU4101PhysicalFreeze
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 70000000
set_option maxRecDepth 16000

/-- Actual numerical code (scheduled rank, physical prefix-word position). -/
def slot (P : RawPlan M) (L W : M.obj) (r : N M) (p : M.obj) (n : N M) :=
  cp (rungIndex P L r n) (asN M (address L W (rank P.I r) p n))

theorem slot_code (P : RawPlan M) (L W : M.obj) {r n : Γ → N M} {p : Γ → M.obj}
    (dr : Num A r) (dp : V A p) (dn : Num A n) : Num A (fun x => slot P L W (r x) (p x) (n x)) :=
  (rung_index_code P L dr dn).cp
    (Num.norm ((word_bank_code W (rung_value_code P L dr dn)).rd (word_code dp dn)))

theorem slot_locates {P : RawPlan M} {L W : M.obj} (trees : AddressTrees M.omega P.a L W)
    {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r))
    {p : M.obj} (gp : IU4103.maps p M.omega M.omega) (n : N M) :
    PhysicalLocation M.omega L W (rank P.I r) p n.v
      (rank P.I (lo (slot P L W r p n))) (hi (slot P L W r p n)).v := by
  have ra := active_mem ar
  obtain ⟨j,nj⟩ := (trees.spaced.omegaSlots _ ra lr n.v).mpr n.ok
  obtain ⟨k,kw,loc⟩ := trees.locate P.H ra gp nj n.ok
  have rr := actual_location_read P trees.ladders trees.words ra loc
  have jP := trees.height.1 _ ra _ (ladderRankBelow trees.ladders nj)
  obtain ⟨i,ji⟩ := IU4103.total P.index jP
  let d : N M := ⟨i,(IU4103.typed P.index ji).2⟩
  have eq : rungIndex P L r n = d := by unfold rungIndex; rw [rr.1]; exact IU4101OrdinalAlphabet.rank_index_read ji
  have e := (active_read (P:=P) (r:=d) ji).1
  have h : (asN M (address L W (rank P.I r) p n)).v = k := by
    let m : N M := ⟨k,kw⟩
    rw [rr.2.1]
    exact congrArg N.v (asN_v m)
  rw [slot,hi_cp,lo_cp,eq,e,h]
  exact loc

theorem slot_parent {P : RawPlan M} {L W : M.obj} (trees : AddressTrees M.omega P.a L W)
    {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r))
    {p : M.obj} (gp : IU4103.maps p M.omega M.omega) (n : N M)
    (sn : IU4102.succ n.v (S n).v) :
    Parent P.a L W P.I (slot P L W r p (S n)) (slot P L W r p n) :=
  physicalLocationParent P.H (active_mem ar) (S n).ok n.ok sn
    (slot_locates trees ar lr gp (S n)) (slot_locates trees ar lr gp n)

theorem slot_moves {P : RawPlan M} {L W U : M.obj} (trees : AddressTrees M.omega P.a L W)
    (act : TreeAction M.omega P.a L W U) {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r))
    {p q : M.obj} (gp : IU4103.maps p M.omega M.omega)
    (move : MovedPath M.omega L W U (rank P.I r) p q) (n : N M) :
    IU4102.rel U (rank P.I (lo (slot P L W r p n)))
      (hi (slot P L W r p n)).v (hi (slot P L W r q n)).v := by
  have ra := active_mem ar
  obtain ⟨t,wt⟩ := trees.moved P.H act.toSlotBank ra lr gp n.ok
  have wp := act.pathPrefix P.H trees ra lr gp move n.v n.ok t wt
  obtain ⟨j,k,l,e,loc,kl,we,tl⟩ := wt
  have copy := loc
  obtain ⟨f,g,nj,_,_,_⟩ := copy
  have lp : PhysicalLocation M.omega L W (rank P.I r) q n.v j l := ⟨t,e,nj,wp,we,tl⟩
  obtain ⟨r',k'⟩ := physicalLocationUnique P.H trees.nats trees.ladders (trees.wordBank ra)
    (slot_locates trees ar lr gp n) loc
  obtain ⟨_,l'⟩ := physicalLocationUnique P.H trees.nats trees.ladders (trees.wordBank ra)
    (slot_locates trees ar lr move.1 n) lp
  rw [r',k',l']
  exact kl

/-- The single internally finite original prefix list frozen from one
genuine temporary tree completion, not chosen independent ancestors. -/
def freeze (P : RawPlan M) (L W : M.obj) (r : N M) (p q : M.obj) (cutoff : N M) :=
  tab cutoff (fun n => cp (slot P L W r p n) (slot P L W r q n))

theorem freeze_code (P : RawPlan M) (L W : M.obj) {r c : Γ → N M} {p q : Γ → M.obj}
    (dr : Num A r) (dp : V A p) (dq : V A q) (dc : Num A c) :
    Num A (fun x => freeze P L W (r x) (p x) (q x) (c x)) :=
  let n := Num.norm (V.last A)
  dc.tab ((slot_code P L W dr.up dp.up n).cp (slot_code P L W dr.up dq.up n))

theorem freeze_read (P : RawPlan M) (L W : M.obj) (r : N M) (p q : M.obj) {n c : N M}
    (h : n < c) : look (freeze P L W r p q c) n = cp (slot P L W r p n) (slot P L W r q n) :=
  look_tab (a:=fun j => cp (slot P L W r p j) (slot P L W r q j))
    (graph_exists ((slot_code P L W (Num.const r) (V.const p) (Num.norm (V.root M))).cp
      (slot_code P L W (Num.const r) (V.const q) (Num.norm (V.root M))))) h

theorem frozen_parent_closed {P : RawPlan M} {L W U : M.obj} (trees : AddressTrees M.omega P.a L W)
    (act : TreeAction M.omega P.a L W U) {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r))
    {p q : M.obj} (gp : IU4103.maps p M.omega M.omega)
    (move : MovedPath M.omega L W U (rank P.I r) p q) (cutoff : N M) :
    let w := freeze P L W r p q cutoff
    (∀ i j : N M, Meets w i j → SameRank i j ∧
      IU4102.rel U (rank P.I (lo i)) (hi i).v (hi j).v) ∧
    (∀ n : N M, S n < cutoff →
      Meets w (slot P L W r p n) (slot P L W r q n) ∧
      Parent P.a L W P.I (slot P L W r p (S n)) (slot P L W r p n) ∧
      Parent P.a L W P.I (slot P L W r q (S n)) (slot P L W r q n)) := by
  have l : lo (freeze P L W r p q cutoff) = cutoff := lo_tab _ _
  constructor
  · rintro i j ⟨n,hn,en⟩
    have h := freeze_read P L W r p q (n:=n) (l ▸ hn)
    have e := h.symm.trans en
    have fi : slot P L W r p n = i := by simpa only [lo_cp] using congrArg lo e
    have fj : slot P L W r q n = j := by simpa only [hi_cp] using congrArg hi e
    rw [←fi,←fj]
    exact ⟨by simp only [SameRank,slot,lo_cp],slot_moves trees act ar lr gp move n⟩
  · intro n h
    have nl := IU823FO.trans (next n) h
    obtain ⟨b,bw,hs⟩ := trees.nats.1.2 n.v n.ok
    have sb : S n = (⟨b,bw⟩ : N M) := by
      apply N.ext
      exact IU4103.succEq P.H (by
        intro x
        change M.mem x (M.sUnion (M.pair n.v (M.pair n.v n.v))) ↔ M.mem x n.v ∨ x = n.v
        rw [M.union_spec]
        constructor
        · rintro ⟨a,ha,hx⟩
          rcases (M.pair_spec _ _ _).mp ha with rfl|rfl
          · exact .inl hx
          · exact .inr (((M.pair_spec _ _ _).mp hx).elim id id)
        · rintro (hx|rfl)
          · exact ⟨n.v,(M.pair_spec _ _ _).mpr (.inl rfl),hx⟩
          · exact ⟨M.pair n.v n.v,(M.pair_spec _ _ _).mpr (.inr rfl),(M.pair_spec _ _ _).mpr (.inl rfl)⟩) hs
    have sn : IU4102.succ n.v (S n).v := congrArg N.v sb |>.symm ▸ hs
    exact ⟨⟨n,l.symm ▸ nl,freeze_read P L W r p q nl⟩,
      slot_parent trees ar lr gp n sn,slot_parent trees ar lr move.1 n sn⟩

end IU4101PhysicalFreeze
