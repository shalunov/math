import MartinLR.Grid.Run
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 420000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Walk.Ops
open MartinLR.Hyp Computes
variable {K : Real M} {o : Fn M} {O : Ops M} {β : N M}

def Correct (O : Ops M) (K : Real M) :=
  ∀ β n m, Cut.Answer K β n m (O.dispatch (cp β (cp n m)))

def Returns (O : Ops M) (x t : N M) := ∃ y, O.Reaches x (done y t)
def Calls (O : Ops M) (β : N M) := ∀ b x t, O.Returns (visit (cp β b) x t) t
def Loop (O : Ops M) (c i m r : N M) :=
  ∀ j, j+r = m → ∀ x t, O.Returns (process (frame c i j) x t) t

theorem returnsD {X T : Γ → N M} (q : O.Effective o) (x : Num A X) (t : Num A T) :
    D A (fun z => O.Returns (X z) (T z)) := by
  apply D.exN
  exact reachesD q x.up ((Num.const _).cp ((Num.norm (V.last A)).cp t.up))

theorem callsD (q : O.Effective o) : LocalPred M O.Calls := by
  intro Γ A I i
  let b := Num.norm (V.last A)
  let x := Num.norm (V.last A.up)
  let t := Num.norm (V.last A.up.up)
  apply D.allN
  apply D.allN
  apply D.allN
  exact returnsD q ((Num.const _).cp ((i.up.up.up.cp b.up.up).cp (x.up.cp t))) t

theorem loopD (q : O.Effective o) (c i m : N M) : LocalPred M (O.Loop c i m) := by
  intro Γ A R r
  let j := Num.norm (V.last A)
  let x := Num.norm (V.last A.up)
  let t := Num.norm (V.last A.up.up)
  apply D.allN
  apply D.imp ((j.add r.up).eq (Num.const _))
  apply D.allN
  apply D.allN
  exact returnsD q ((Num.const _).cp (((Num.const c).cp ((Num.const i).cp j.up.up)).cp
    (x.up.cp t))) t

theorem prepend (q : O.Effective o) (a : O.Reaches x y) (b : O.Returns y z) :
    O.Returns x z := by
  obtain ⟨w,c⟩ := b
  exact ⟨_,chain q a c⟩

theorem get (v : O.Correct K) (c x : N M) :
    Cut.Answer K (cutOf c) (lo (ledger x)) (ledger x) (O.dispatch (key c x)) :=
  v _ _ _

theorem no_zero (h : Full K) (l : Cut.Limit K β) {n p : N M}
    (a : Cut.Answer K β n p x) : x ≠ 0 := by
  rcases a with ⟨e,_⟩|⟨_,_,rfl⟩|⟨_,_,_,_,_,_,rfl⟩
  · rw [e] at l
    exact False.elim (h.2.2 _ (Cut.before.mp l.1))
  · exact sn _
  exact sn _

theorem process_all (full : Full K) (q : O.Effective o) (v : O.Correct K)
    (l : Cut.Limit K (cutOf c))
    (ih : ∀ j, Cut.below K (cutOf c) j → O.Calls (S j))
    (i x t : N M) : O.Returns (process (frame c i 0) x t) t := by
  let m := bits (frame c i 0)
  have e (j) : bits (frame c i j) = m := by simp only [bits,frame,lo_cp,hi_cp,m]
  have a (j) : index (frame c i j) = j := by simp only [index,frame,hi_cp]
  have w : O.Loop c i (pow m) (pow m) := by
    apply D.ind (r:=O.Loop c i (pow m)) (loopD q _ _ _ (Num.norm (V.root _))) _ _ (pow m)
    · intro j h y z
      rw [show j+0 = j from p0 _] at h
      refine ⟨y,one q ?_⟩
      rw [process_eq,splitAt,ite_eq_right]
      intro b
      have t := b.1
      rw [e j,a j,h] at t
      exact ir _ t
    intro r g j h y z
    let B := frame c i j
    by_cases t : index B < pow (bits B) ∧ O.gate B = 1
    · let u := O.dispatch (key (lo B) y)
      have d : O.Reaches (process B y z) (visit (part B u) y (push B u z)) :=
        one q (by rw [process_eq,splitAt,ite_eq_left t])
      apply prepend q d
      have z' : lo B = c := lo_cp _ _
      have b : Cut.Answer K (cutOf c) (lo (ledger y)) (ledger y) u := by
        rw [←z']; exact get v _ _
      have s := ih _ (Cut.smaller b (no_zero full l b))
      obtain ⟨y',w⟩ := s (hi (part B u)) y (push B u z)
      have t' : cp (S (hi (pred u))) (hi (part B u)) = part B u := by
        simp only [part,node,hi_cp]
      rw [t'] at w
      apply prepend q w
      apply prepend q (one q (pop_eq O B u z y'))
      have r' : S j+r = pow m := by rw [succ_add];rw [show j+S r = j+1+r by rw [succ_add];grind] at h;exact h
      have b' : onward B = frame c i (S j) := by simp only [onward,B,frame,index,lo_cp,hi_cp]
      rw [b']
      exact g _ r' _ _
    exact ⟨y,one q (by rw [process_eq,splitAt,ite_eq_right t])⟩
  exact w 0 (by grind) x t
/-- Internal well-founded induction across the entire stack. Even
    the step count, number of active children and ledger updates may
    depend on the dynamically selected earlier children. -/
theorem terminates (full : Full K) (q : O.Effective o) (v : O.Correct K)
    (c x t : N M) : O.Returns (visit c x t) t := by
  have w (β) : O.Calls β := by
    apply Cut.induction full (callsD q)
    intro b ih z y t
    let C := cp b z
    let u := O.dispatch (key C y)
    have d : Cut.Answer K b (lo (ledger y)) (ledger y) u := by
      have l := get v C y
      rw [show cutOf C = b from lo_cp _ _] at l
      exact l
    apply prepend q (one q (visit_eq O C y t))
    unfold enter
    dsimp only
    split
    · exact ⟨_,0,start q _⟩
    next h =>
      have g := ih _ (Cut.smaller d h)
      split
      · exact g _ _ _
      next p =>
        have l : Cut.Limit K b := by
          rcases d with ⟨_,e⟩|⟨i,_,e⟩|l
          · exact False.elim (h e)
          · exact False.elim (p (show lo (pred u) = 0 by rw [e,pred_s,lo_cp]))
          exact l.1
        have e : cutOf C = b := lo_cp _ _
        exact process_all full q v (c:=C) (by rw [e]; exact l)
          (by rw [e];exact ih) _ _ _
  have e := w (lo c) (hi c) x t
  rwa [full_pair] at e

def input (z : N M) := visit (lo z) (hi z) 0

theorem compiler (full : Full K) (q : O.Effective o) (v : O.Correct K) :
    ∃ F : Fn M, Computes o F ∧ ∀ c x, O.Reaches (visit c x 0) (done (F (cp c x)) 0) := by
  let P := fun z y => O.run (input z) (lo y) = done (hi y) 0
  have d : Check o (fun z => P (lo z) (hi z)) :=
    Check.eq (runPC q ((kon 1).pair (ident.left.left.pair (ident.left.right.pair (kon 0))))
      ident.right.left) ((kon 0).pair (ident.right.right.pair (kon 0)))
  have w (z : N M) : ∃ y, P z y := by
    obtain ⟨t,n,p⟩ := terminates full q v (lo z) (hi z) 0
    exact ⟨cp n t,by unfold P;rw [lo_cp,hi_cp];exact p⟩
  obtain ⟨f,a,b⟩ := choose_check (P:=P) d w
  refine ⟨_,a.right,fun c x => ⟨lo (f (cp c x)),?_⟩⟩
  have e := b (cp c x)
  simp only [P,input,lo_cp,hi_cp] at e
  exact e
end Schedule.Walk.Ops

end MartinLR.Grid
