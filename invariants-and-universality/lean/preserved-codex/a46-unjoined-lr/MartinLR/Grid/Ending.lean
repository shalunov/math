import MartinLR.Grid.Actions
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

namespace Schedule.Walk
open Computes RR.Internal.Cubical MartinLR.Hyp
variable {o d' : Fn M} {K Z : Real M} {O : Ops M} {β : N M}

def recent (x : N M) := lo (lo (transcript x))
def Ends (Z : Real M) (c : N M) := addr c = rank Z (dep c)
theorem recentD {X : Γ → N M} (x : Num A X) : Num A (fun z => recent (X z)) :=
  x.hi.hi.hi.hi.hi.lo.lo
theorem endsD {C : Γ → N M} (Z : Real M) (c : Num A C) :
    D A (fun z => Ends Z (C z)) :=
  c.hi.hi.hi.lo.eq (rankD (RV.const Z) c.hi.hi.lo)
theorem recent_reserve (K : Real M) (b r x : N M) :
    recent (reserveOp K (resume b r x)) = recent x := by
  simp only [reserve_at,recent,transcript,reserve,hi_cp]
theorem recent_leaf (f g : Fn M) (c x : N M) :
    recent (leaf f g (cp c x)) = c := by
  rw [recent,(log_entry f g c x).2.2.2.2,item,lo_cp,lo_cp]

namespace Ops
def EndsCalls (O : Ops M) (Z : Real M) (β : N M) :=
  ∀ a, Ends Z (cp β a) → ∀ x t, ∃ y, O.Reaches (visit (cp β a) x t) (done y t) ∧ Ends Z (recent y)

theorem endD (q : O.Effective o) (Z : Real M) : LocalPred M (O.EndsCalls Z) := by
  intro Γ A I b
  let c := b.up.cp (Num.norm (V.last A))
  let x := Num.norm (V.last A.up)
  let t := Num.norm (V.last A.up.up)
  let y := Num.norm (V.last A.up.up.up)
  apply D.allN
  apply D.imp (endsD Z c)
  apply D.allN
  apply D.allN
  apply D.exN
  exact (reachesD q ((Num.const _).cp (c.up.up.up.cp (x.up.up.cp t.up)))
    ((Num.const _).cp (y.cp t.up))).and (endsD Z (recentD y))

theorem skipped (q : O.Effective o) (h : Full K) (v : O.Correct K)
    (i x t : N M)
    (a : ∀ j, j < n → let B := frame c i j
      index B < pow (bits B) ∧ O.gate B = 1) :
    ∃ y, O.Reaches (process (frame c i 0) x t) (process (frame c i n) y t) := by
  apply D.ind (r:=fun j => j ≤ n → ∃ y,
    O.Reaches (process (frame c i 0) x t) (process (frame c i j) y t)) _ _ _ n (refl _)
  · let j := Num.norm (V.root M)
    let y := Num.norm (V.last (base M))
    apply D.imp (j.le (Num.const _))
    apply D.exN
    exact reachesD q (Num.const _) ((Num.const _).cp
      (((Num.const _).cp ((Num.const _).cp j.up)).cp (y.cp (Num.const _))))
  · exact fun _ => ⟨x,0,start q _⟩
  intro j ih g
  obtain ⟨y,r⟩ := ih (le_of_lt (Sle.mp g))
  let B := frame c i j
  let u := O.dispatch (key (lo B) y)
  have p : O.Reaches (process B y t) (visit (part B u) y (push B u t)) :=
    one q (by rw [process_eq,splitAt,ite_eq_left (a j (Sle.mp g))])
  obtain ⟨y',b⟩ := terminates h q v (part B u) y (push B u t)
  have w : onward B = frame c i (S j) := by simp only [onward,B,frame,index,lo_cp,hi_cp]
  have t' := pop_eq O B u t y'
  rw [w] at t'
  exact ⟨_,chain q r (chain q p (chain q b (one q t')))⟩

theorem end_limit (q : O.Effective o) (h : Full K) (v : O.Correct K)
    (l : Cut.Limit K (cutOf c)) (g : O.gate = Walk.gate Z) (d : O.reserve = reserveOp K)
    (i x t : N M) (e : Ends Z c)
    (ih : ∀ j, Cut.below K (cutOf c) j → O.EndsCalls Z (S j)) :
    ∃ y, O.Reaches (process (frame c i 0) x t) (done y t) ∧ Ends Z (recent y) := by
  let b := bits (frame c i 0)
  let k := stop Z (dep c) (addr c) b
  obtain ⟨a,r,p,m⟩ := Schedule.terminal (Z:=Z) (d:=dep c) (a:=addr c) e.symm b
  have active (j) : (index (frame c i j) < pow (bits (frame c i j)) ∧ O.gate (frame c i j) = 1) ↔
      live Z (dep c) (addr c) b j := by
    rw [g,gate_live]
    simp only [b,bits,frame,index,lo_cp,hi_cp]
  obtain ⟨y,w⟩ := skipped (n:=k) q h v i x t (fun j t => (active _).mpr
    ⟨IU823FO.trans t a,le_of_lt (Sle.mp (p j t))⟩)
  let B := frame c i k
  let u := O.dispatch (key (lo B) y)
  have enter : O.Reaches (process B y t) (visit (part B u) y (push B u t)) :=
    one q (by rw [process_eq,splitAt,ite_eq_left ((active _).mpr ⟨a,.inl r⟩)])
  have z : lo B = c := lo_cp _ _
  have ans : Cut.Answer K (cutOf c) (lo (ledger y)) (ledger y) u := by
    rw [←z];exact get v _ _
  have term : Ends Z (part B u) := by
    simp only [Ends,part,node,lo_cp,hi_cp,addr,dep,B,frame,index,bits]
    change boundary (addr c) (childPlan i (exponent c) (height c)).bits k = _
    have hbits : (childPlan i (exponent c) (height c)).bits = b := by
      simp only [b,bits,frame,lo_cp,hi_cp]
    rw [hbits];exact r
  have tail_eq : cp (S (hi (pred u))) (hi (part B u)) = part B u := by
    simp only [part,node,hi_cp]
  obtain ⟨z',r',e'⟩ := ih _ (Cut.smaller ans (no_zero h l ans)) (hi (part B u))
    (by rw [tail_eq];exact term) y (push B u t)
  rw [tail_eq] at r'
  let final := O.reserve (resume B (pred (lo (pred u))) z')
  have f : O.Reaches (done z' (push B u t)) (process (frame c i (S k)) final t) := by
    have v := pop_eq O B u t z'
    rw [show onward B = frame c i (S k) by simp only [onward,B,frame,index,lo_cp,hi_cp]] at v
    exact one q v
  have y' : O.Reaches (process (frame c i (S k)) final t) (done final t) :=
    one q (by rw [process_eq,splitAt,ite_eq_right (fun e => m _ (next _) ((active _).mp e))])
  refine ⟨final,chain q w (chain q enter (chain q r' (chain q f y'))),?_⟩
  rw [show recent final = recent z' by unfold final;rw [d,recent_reserve]]
  exact e'
end Ops
end Schedule.Walk

end MartinLR.Grid
