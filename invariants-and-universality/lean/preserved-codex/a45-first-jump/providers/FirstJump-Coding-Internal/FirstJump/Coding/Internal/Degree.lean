import IU823Interpret
import J821FirstFit
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Coding.Internal
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4200
variable {s f : Fn M} {x y r t R : Real M} {n m d i j l k : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}

/-- A word in the internal schedule encodes the read position, the number
of fresh bits and a table on the canonical words of that length. -/
def pos (s : Fn M) (d : N M) := lo (s d)
def width (s : Fn M) (d : N M) := lo (hi (s d))
def table (s : Fn M) (d : N M) := hi (hi (s d))

def leftTape (R : Real M) := tape (fun i => bit R (ev i))
def rightTape (R : Real M) := tape (fun i => bit R (S (ev i)))
def stream (x R : Real M) := join (join x (leftTape R)) (rightTape R)

def readWord (t : Real M) (p j : N M) := tab j (fun i => bit t (plus p i))
def draw (s : Fn M) (t : Real M) (d : N M) :=
  look (table s d) (readWord t (pos s d) (width s d))
def mark (s : Fn M) (x R : Real M) (d : N M) :=
  cp (draw s (rightTape R) d) (bit (stream x R) d)
def v (s : Fn M) (x R : Real M) := code (mark s x R)
def vd (s : Fn M) (d : N M) (x R : Real M) :=
  tape (fun i => if lo i < d then bit (v s x R) i else 0)

theorem leftD (a : RV A X) : RV A (fun z => leftTape (X z)) :=
  let i := Num.norm (V.last A)
  FnV.tape (bitD a.up (i.add i))
theorem rightD (a : RV A X) : RV A (fun z => rightTape (X z)) :=
  let i := Num.norm (V.last A)
  FnV.tape (bitD a.up (i.add i).s)
theorem left_bit (R : Real M) (i : N M) : bit (leftTape R) i = bit R (ev i) := by
  have g : Inside (fun i => bit R (ev i)) :=
    ((Computes.self (bitIn R)).ap (Computes.ident.add Computes.ident)).1
  rw [leftTape,g.bit_tape,bit_bool]
theorem right_bit (R : Real M) (i : N M) : bit (rightTape R) i = bit R (S (ev i)) := by
  have g : Inside (fun i => bit R (S (ev i))) :=
    ((Computes.self (bitIn R)).ap (Computes.ident.add Computes.ident).succ).1
  rw [rightTape,g.bit_tape,bit_bool]

@[simp] theorem left_join (r t : Real M) : leftTape (join r t) = r :=
  Real.by_bit fun i => (left_bit _ _).trans (join_spec r t i).1
@[simp] theorem right_join (r t : Real M) : rightTape (join r t) = t :=
  Real.by_bit fun i => (right_bit _ _).trans (join_spec r t i).2
theorem rejoin (R : Real M) : join (leftTape R) (rightTape R) = R := by
  apply Real.by_bit
  intro i
  rcases parity i with ⟨j,rfl|rfl⟩
  · exact (join_spec _ _ j).1.trans (left_bit R j)
  exact (join_spec _ _ j).2.trans (right_bit R j)

theorem streamD (a : RV A X) (b : RV A Y) :
    RV A (fun z => stream (X z) (Y z)) := (a.join (leftD b)).join (rightD b)

theorem wordD (a : RV A X) (p : Num A I) (j : Num A J) :
    Num A (fun z => readWord (X z) (I z) (J z)) :=
  j.tab (r:=fun z i => bit (X z) (plus (I z) i))
    (bitD a.up (p.up.add (Num.norm (V.last A))))

theorem drawD (u : FnV A F) (b : RV A Y) (i : Num A I) :
    Num A (fun z => draw (F z) (Y z) (I z)) :=
  let a := u.call i
  a.hi.hi.look (wordD b a.lo a.hi.lo)

theorem markD (u : FnV A F) (a : RV A X) (b : RV A Y) :
    FnV A (fun z => mark (F z) (X z) (Y z)) :=
  let i := Num.norm (V.last A)
  (drawD u.up (rightD b.up) i).cp (bitD (streamD a.up b.up) i)

theorem codeD (u : FnV A F) : RV A (fun z => code (F z)) :=
  let i := Num.norm (V.last A)
  FnV.tape (t:=fun z => codeFn (F z))
    (Num.cond ((u.up.call i.lo).eq i.hi) (Num.const _) (Num.const _))

theorem vD (u : FnV A F) (a : RV A X) (b : RV A Y) :
    RV A (fun z => v (F z) (X z) (Y z)) := codeD (markD u a b)

theorem vdD (u : FnV A F) (i : Num A I) (a : RV A X) (b : RV A Y) :
    RV A (fun z => vd (F z) (I z) (X z) (Y z)) :=
  let j := Num.norm (V.last A)
  FnV.tape (t:=fun z k => if lo k < I z then bit (v (F z) (X z) (Y z)) k else 0)
    (Num.cond (j.lo.lt i.up) (bitD (vD u.up a.up b.up) j) (Num.const _))

theorem mark_in (h : Inside s) (x R : Real M) : Inside (mark s x R) :=
  (markD (A:=base M) (FnV.fixed h) (RV.const x) (RV.const R)).internal M.empty

theorem code_bit (h : Inside f) (i : N M) :
    bit (code f) i = if f (lo i) = hi i then 1 else 0 := by
  have u : Inside (codeFn f) := by
    let a := Num.norm (V.root M)
    exact graph_exists (Num.cond (((FnV.fixed h).call a.lo).eq a.hi) (Num.const _) (Num.const _))
  rw [code,u.bit_tape,codeFn]
  split <;> simp only [b1,b0]

theorem vd_bit (s : Fn M) (d : N M) (x R : Real M) (i : N M) :
    bit (vd s d x R) i = if lo i < d then bit (v s x R) i else 0 := by
  let a := Num.norm (V.root M)
  have u : Inside (fun i => if lo i < d then bit (v s x R) i else 0) :=
    graph_exists (Num.cond (a.lo.lt (Num.const _)) (bitD (RV.const _) a) (Num.const _))
  rw [vd,u.bit_tape]
  split <;> simp only [bit_bool,b0]

theorem marker (h : Inside s) (x R : Real M) (d k : N M) :
    bit (v s x R) (cp d k) = 1 ↔ mark s x R d = k := by
  rw [v,code_bit (mark_in h _ _),lo_cp,hi_cp]
  by_cases e : mark s x R d = k <;> simp only [e,ite_true,ite_false,Ne.symm nz]

open Computes

theorem code_le {o : Real M} (h : Computes (bit o) f) : TLe (code f) o := by
  have g := h.ap ident.left
  apply ((g.iflt ident.right (kon 0) (ident.right.iflt g (kon 0) (kon 1)))).cong
  intro i
  rw [code_bit h.1]
  rcases split_lt (f (lo i)) (hi i) with u|u
  · rw [ite_eq_left u,ite_eq_right (ne_of_lt u)]
  rw [ite_eq_right (nlt u)]
  rcases u with u|u
  · rw [ite_eq_right (by rw [u]; exact ir _),ite_eq_left u.symm]
  rw [ite_eq_left u,ite_eq_right (Ne.symm (ne_of_lt u))]

theorem mark_pc (hs : Computes (bit y) s) (a : TLe x y) (b : TLe R y) :
    Computes (bit y) (mark s x R) := by
  have l : TLe (leftTape R) y := ((Computes.ap b (ident.add ident))).cong
    (fun i => (left_bit R i).symm)
  have t : TLe (rightTape R) y := ((Computes.ap b (ident.add ident).succ)).cong
    (fun i => (right_bit R i).symm)
  have w : Computes (bit y) (fun i => readWord (rightTape R) (pos s i) (width s i)) :=
    Computes.tab (r:=fun i j => bit (rightTape R) (plus (pos s i) j)) hs.right.left
      (Computes.ap t ((hs.left.ap ident.left).add ident.right))
  exact (hs.right.right.look w).pair (join_le (join_le a l) t)

theorem join_le_v (h : Inside s) (x R : Real M) : TLe (join x R) (v s x R) := by
  have dec : TLe (stream x R) (v s x R) :=
    (codeRead (mark_in h x R) (TLe.refl _)).right.cong (fun i => hi_cp _ _)
  have a := (join_l _ _).trans dec
  have b := (join_r _ _).trans dec
  have c := join_le ((join_r _ _).trans a) b
  rw [rejoin] at c
  exact join_le ((join_l _ _).trans a) c

theorem degree (s : Fn M) (h : Inside s) :
    ∃ b : Real M, ∀ x, TLe b x → ∀ R,
      IU823FO.degree (v s x R) = IU823FO.degree (join x R) := by
  refine ⟨code s,fun x hx R => (degree_eq _ _).mpr ⟨?_,join_le_v h x R⟩⟩
  exact code_le (mark_pc (codeRead h (hx.trans (join_l x R))) (join_l _ _) (join_r _ _))

end FirstJump.Coding.Internal
