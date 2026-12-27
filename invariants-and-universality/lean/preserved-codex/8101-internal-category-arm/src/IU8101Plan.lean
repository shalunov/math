import IU8101Transition

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace Category
variable {X Dm C R E W O U L x y z t : M.obj} {h n m : N M}
open ProductSpace

/-- One fixed quotient tuple t and one representing array x. The
state code pairs a prefix length with a slot of its total enumeration. -/
structure Plan (M : Model.{u}) where
  X : M.obj
  Dm : M.obj
  C : M.obj
  E : M.obj
  W : M.obj
  L : M.obj
  t : M.obj
  x : M.obj
  F : M.obj
  h : N M

namespace Plan
variable (D : Plan M)
def nth (m j : N M) :=
  read M (read M (read M D.F (cp 0 m).v) j.v) (rest M (initial M m.v) D.x)
def atState (i : N M) := D.nth (lo i) (hi i)
def Sound (i : N M) :=
  D.h ≤ lo i ∧ M.mem (D.atState i) (Part M D.X (initial M (lo i).v)) ∧
    q M D.X D.E (initial M (lo i).v) (D.atState i) = rest M (initial M (lo i).v) D.t ∧
      Good M D.X D.Dm D.C D.W (lo i) (D.atState i)
def Can (i m : N M) := lo i < m ∧ Available M D.X D.Dm D.C D.W D.L (lo i) m (D.atState i)
def length (i : N M) := pick 0 (Machine.Smallest (D.Can i))
def Fits (i m j : N M) :=
  rest M (initial M (lo i).v) (D.nth m j) = D.atState i ∧
  M.mem (D.nth m j) (Eligible M D.X D.Dm D.C D.W D.L (lo i) m)
def slot (i m : N M) := pick 0 (Machine.Smallest (D.Fits i m))
def advance (i : N M) := cp (D.length i) (D.slot i (D.length i))
def route (b : N M) := iter b (fun _ => D.advance)

theorem nthV {m j : Γ → N M} (v : Num A m) (w : Num A j) :
    V A (fun z => D.nth (m z) (j z)) :=
  (((V.const D.F).rd ((Num.const 0).cp v).v).rd w.v).rd (restV (prefixV v.v) (V.const _))

theorem stateV {i : Γ → N M} (v : Num A i) : V A (fun z => D.atState (i z)) :=
  D.nthV v.lo v.hi

theorem soundD {i : Γ → N M} (v : Num A i) : IU823FO.D A (fun z => D.Sound (i z)) := by
  let l := prefixV v.lo.v
  let x := D.stateV v
  exact ((Num.const D.h).le v.lo).and ((x.mem (partV D.X l)).and
    (((qV (V.const _) (V.const _) l x).eq (restV l (V.const _))).and
      (goodD _ _ _ _ v.lo x)))

theorem canD {i m : Γ → N M} (v : Num A i) (w : Num A m) :
    IU823FO.D A (fun z => D.Can (i z) (m z)) :=
  (v.lo.lt w).and (availableD _ _ _ _ _ v.lo w (D.stateV v))
theorem lengthN {i : Γ → N M} (v : Num A i) : Num A (fun z => D.length (i z)) := by
  unfold length Machine.Smallest
  apply Num.pick
  repeat' first | with_reducible apply canD | fo2
theorem fitsD {i m j : Γ → N M} (v : Num A i) (w : Num A m) (u : Num A j) :
    IU823FO.D A (fun z => D.Fits (i z) (m z) (j z)) :=
  ((restV (prefixV v.lo.v) (D.nthV w u)).eq (D.stateV v)).and
    ((D.nthV w u).mem (eligibleV _ _ _ _ _ v.lo w))
theorem slotN {i m : Γ → N M} (v : Num A i) (w : Num A m) :
    Num A (fun z => D.slot (i z) (m z)) := by
  unfold slot Machine.Smallest
  apply Num.pick
  repeat' first | with_reducible apply fitsD | fo2
theorem step : Step (M:=M) (fun _ => D.advance) :=
  fun _ v => (D.lengthN v).cp (D.slotN v (D.lengthN v))
theorem routeN (b : N M) {i : Γ → N M} (v : Num A i) :
    Num A (fun z => D.route b (i z)) :=
  Num.iter (s:=fun _ _ => D.advance) (Num.const b) v
    (D.step (Num.norm (V.last _).up) (Num.norm (V.last _)))

structure Ready (_ad : AD M) (R O : M.obj) : Prop where
  family : CBER M D.X D.Dm D.C R D.E
  witness : GDelta M D.X D.Dm D.W O
  boxes : BoxTable M D.X D.Dm O D.L
  array : M.mem D.x (Part M D.X M.omega)
  quotient : q M D.X D.E M.omega D.x = D.t
  lists : ∀ n : N M, Enumerates M D.X D.Dm D.E (initial M n.v) (read M D.F (cp 0 n).v)
  pass : Passes M D.X D.Dm D.C D.E D.W D.L D.h D.t

variable {D} {i j b : N M}
namespace Ready
variable {ad : AD M} (p : D.Ready ad R O)
include p

theorem lists_iff (m : N M) (r : M.obj) :
    M.mem r (Part M D.X (initial M m.v)) ∧
    q M D.X D.E (initial M m.v) r = rest M (initial M m.v) D.t ↔
    ∃ j, D.nth m j = r := by
  have k := (p.lists m).2.2 _ (rest_mem (prefix_sub m) p.array) r
  rw [q_rest (prefix_sub m),p.quotient,eq_comm (a:=rest M (initial M m.v) D.t)] at k
  exact k

theorem next_length (h : D.Sound i) : Machine.Smallest (D.Can i) (D.length i) := by
  obtain ⟨k,l⟩ := Machine.least (P:=D.Can i)
    (D.canD (Num.const _) (Num.norm (V.root M)))
    (good_step ad p.family.codes p.witness p.boxes h.2.1 h.2.2.2)
  rwa [show D.length i = k from pick_spec (p:=Machine.Smallest (D.Can i)) l
    (fun _ v => Machine.Smallest.eq v l)]

theorem next_slot (h : D.Sound i) (l : D.Can i m) :
    Machine.Smallest (D.Fits i m) (D.slot i m) := by
  have a := p.pass (lo i) m h.1 l.1
  obtain ⟨r,v,w,e,u⟩ := a _ h.2.1
    (h.2.2.1.trans (rest_rest (prefix_mono (le_of_lt l.1)) D.t).symm) l.2
  obtain ⟨j,b⟩ := (p.lists_iff m r).mp ⟨v,w⟩
  have t : D.Fits i m j := by unfold Fits; rw [b]; exact ⟨e,u⟩
  obtain ⟨k,z⟩ := Machine.least (P:=D.Fits i m)
    (D.fitsD (Num.const _) (Num.const _) (Num.norm (V.root M))) ⟨j,t⟩
  rwa [show D.slot i m = k from pick_spec (p:=Machine.Smallest (D.Fits i m)) z
    (fun _ v => Machine.Smallest.eq v z)]

theorem progress (h : D.Sound i) :
    D.Sound (D.advance i) ∧ lo i < lo (D.advance i) ∧
      rest M (initial M (lo i).v) (D.atState (D.advance i)) = D.atState i ∧
      M.mem (D.atState (D.advance i)) (read M D.L (cp (lo i) (lo (D.advance i))).v) := by
  have l := (p.next_length h).1
  have w := (p.next_slot h l).1
  have a := (p.lists_iff (D.length i) (D.nth (D.length i) (D.slot i (D.length i)))).mpr
    ⟨_,rfl⟩
  have t := (eligible_spec _ _ _ _ _ _ _ _ _).mp w.2
  simp only [Sound,atState,advance,lo_cp,hi_cp]
  exact ⟨⟨ll h.1 (.inr l.1),a.1,a.2,t.2.2⟩,l.1,w.1,t.2.1⟩

end Ready
end Plan
end Category
end IU8101.FO
