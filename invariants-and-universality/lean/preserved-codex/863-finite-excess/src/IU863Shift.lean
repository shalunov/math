import IU863Preserve
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 4800

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {x y z : Γ → Real M} {f g : Γ → M.obj}

namespace Masking
variable {a b c : Real M} {q j : N M} {o f₀ g₀ : Fn M}

/-- Even indices are nonnegative rows. Odd indices run backwards
from row minus one. -/
def inc (p : N M) := if hi (div2 p) = 0 then S (S p) else pred (pred p)
def dec (p : N M) :=
  if p = 0 then 1 else if hi (div2 p) = 0 then pred (pred p) else S (S p)

theorem inc_ev (i : N M) : inc (ev i) = ev (S i) := by
  rw [inc,div_even,hi_cp,ite_eq_left rfl,evS]
theorem dec_inc (p : N M) : dec (inc p) = p := by
  rcases parity p with ⟨i,rfl|rfl⟩
  · rw [inc_ev,dec,div_even,hi_cp,evS]; simp [sn]
  rcases casesN i with rfl|⟨i,rfl⟩
  · rw [inc,div_odd,hi_cp,ite_eq_right nz,ev0]; simp [dec]; rfl
  rw [inc,div_odd,hi_cp,ite_eq_right nz,evS,pred_s,pred_s,dec,div_odd,hi_cp,
    ite_eq_right (sn _),ite_eq_right nz]
theorem inc_dec (p : N M) : inc (dec p) = p := by
  rcases parity p with ⟨i,rfl|rfl⟩
  · rcases casesN i with rfl|⟨i,rfl⟩
    · rw [dec,ev0,ite_eq_left rfl,inc,show (1:N M) = S (ev 0) by rw [ev0]; rfl,
        div_odd,hi_cp,ite_eq_right nz]; simp
    rw [dec,div_even,hi_cp,evS,ite_eq_right (sn _),ite_eq_left rfl,pred_s,pred_s,inc_ev,evS]
  rw [dec,div_odd,hi_cp,ite_eq_right (sn _),ite_eq_right nz,
    show S (S (S (ev i))) = S (ev (S i)) by rw [evS],inc,div_odd,hi_cp,ite_eq_right nz,evS,
    pred_s,pred_s]

/-- A forest of columns. At each vertex at most one generator points
towards a lower column or fixes the vertex. All others push a symbol. -/
def top (j p : N M) : N M := if p = 0 then 0 else if lo (pred p) = j then 1 else 0
def pushCol (j p : N M) := S (cp j p)
def tailCol (p : N M) := hi (pred p)
def flip (j p : N M) :=
  if top j p = 0 then pushCol j p else if top j (tailCol p) = 0 then tailCol p else p

theorem tail_push (j p : N M) : tailCol (pushCol j p) = p := by
  rw [tailCol,pushCol,pred_s,hi_cp]
theorem top_push (j p : N M) : top j (pushCol j p) = 1 := by
  rw [top,pushCol,ite_eq_right (sn _),pred_s,lo_cp,ite_eq_left rfl]
theorem push_tail {p : N M} (h : top j p ≠ 0) : pushCol j (tailCol p) = p := by
  rcases casesN p with rfl|⟨i,rfl⟩
  · exact (h (ite_eq_left rfl)).elim
  have t : lo i = j := by
    apply Classical.byContradiction; intro e
    exact h (by rw [top,ite_eq_right (sn _),pred_s,ite_eq_right e])
  rw [pushCol,tailCol,pred_s,← t,coords]

theorem flip_twice (j p : N M) : flip j (flip j p) = p := by
  by_cases h : top j p = 0
  · have f : flip j p = pushCol j p := ite_eq_left h
    rw [f,flip,top_push,ite_eq_right nz,tail_push,ite_eq_left h]
  by_cases t : top j (tailCol p) = 0
  · have f : flip j p = tailCol p := by rw [flip,ite_eq_right h,ite_eq_left t]
    rw [f,flip,ite_eq_left t,push_tail h]
  have f : flip j p = p := by rw [flip,ite_eq_right h,ite_eq_right t]
  rw [f,f]
theorem expands_except (p : N M) : ∃ i, ∀ j, j ≠ i → p < flip j p := by
  refine ⟨lo (pred p),fun j h => ?_⟩
  have e : top j p = 0 := by unfold top; rw [ite_eq_right (Ne.symm h)]; simp
  rw [flip,ite_eq_left e]; exact ltS.mpr (cpR _ _)

/-- Program operations used uniformly at every shift. -/
theorem top_comp (u : Computes o f₀) (v : Computes o g₀) :
    Computes o (fun i => top (f₀ i) (g₀ i)) := by
  apply (v.ifz (.kon 0) ((v.prev.left.iflt u (.kon 0) (u.iflt v.prev.left
    (.kon 0) (.kon 1))))).cong
  intro i
  unfold top
  rcases split_lt (lo (pred (g₀ i))) (f₀ i) with h|r
  · simp [h,ne_of_lt h]
  rcases r with h|h
  · simp [h,ir]
  simp [h,Ne.symm (ne_of_lt h),nlt (.inr h)]
theorem flip_comp (u : Computes o f₀) (v : Computes o g₀) :
    Computes o (fun i => flip (f₀ i) (g₀ i)) :=
  (top_comp u v).ifz (u.pair v).succ ((top_comp u v.prev.right).ifz v.prev.right v)
theorem inc_comp (v : Computes o g₀) : Computes o (fun i => inc (g₀ i)) :=
  ((compDiv o).ap v).right.ifz v.succ.succ v.prev.prev
theorem dec_comp (v : Computes o g₀) : Computes o (fun i => dec (g₀ i)) :=
  v.ifz (.kon 1) (((compDiv o).ap v).right.ifz v.prev.prev v.succ.succ)

def up (j p : N M) := cp (inc (lo p)) (flip j (hi p))
def down (j p : N M) := cp (dec (lo p)) (flip j (hi p))
def roll (j : N M) (a : Real M) := tape (fun p => bit a (up j p))
def move (j : N M) (a : Real M) := join (roll j (left a)) (right a)

theorem roll_comp (a : Real M) (j : N M) :
    Computes (bit a) (fun p => bit a (up j p)) :=
  (Computes.self (bitIn a)).ap ((inc_comp Computes.ident.left).pair
    (flip_comp (.kon j) Computes.ident.right))
theorem roll_bit (a : Real M) (j p : N M) :
    bit (roll j a) p = bit a (up j p) :=
  ((roll_comp a j).1.bit_tape _).trans (bit_bool _ _)
theorem move_degree (j : N M) (a : Real M) : degree a = degree (move j a) := by
  have l : TLe (roll j (left a)) (left a) :=
    (roll_comp _ _).cong (fun p => (roll_bit _ _ p).symm)
  have r : TLe (left a) (roll j (left a)) := by
    apply ((Computes.self (bitIn (roll j (left a)))).ap
      ((dec_comp Computes.ident.left).pair (flip_comp (.kon j) Computes.ident.right))).cong
    intro p
    rw [roll_bit,up,lo_cp,hi_cp,inc_dec,flip_twice,coords]
  apply (degree_eq _ _).mpr
  refine ⟨?_,join_le (l.trans (left_le _)) (right_le _)⟩
  have t := join_le (r.trans (join_l _ (right a))) (join_r _ _)
  rwa [split_join] at t

theorem moveD (M : Model.{u}) : Prefix.Moves M move := by
  intro Γ A x i d r
  apply RV.join _ (rightD r)
  apply FnV.tape (t:=fun a p => bit (left (x a)) (up (i a) p))
  let p := Num.norm (V.last A)
  apply bitD (leftD r).up
  apply Num.cp (((FnV.fixed (inc_comp (o:=id) Computes.ident).1).call p.lo))
  unfold flip top pushCol tailCol; fd

/-- The difference of the two wavefronts is constant along each
nonnegative row and advances one row at every child. -/
def Plan (a b c : Real M) (q : N M) :=
  ∀ n p, bx (bit (left a) (cp (ev n) p)) (bit (left b) (cp (ev n) p)) =
    bit c (plus q n)
theorem plan_mask (a : Real M) : Plan a (mask a) (right a) 0 := by
  intro n p
  rw [mask,left_join,mix_bit,row,lo_cp,div_even,lo_cp,zp,bxc,bxc
    (bit (left a) _) (bit (right a) _),bxlaw,bit_bool]
theorem Plan.next (h : Plan a b c q) (j : N M) : Plan (move j a) (move j b) c (S q) := by
  intro n p
  rw [move,move,left_join,left_join,roll_bit,roll_bit,up,lo_cp,hi_cp,inc_ev,h,ps,sp]
theorem Plan.bit (h : Plan a b c q) : bx (bit a 0) (bit b 0) = bit c q := by
  have t := h 0 0
  rw [ev0,cp,p0,p0,t0,left_bit,left_bit,ev0,p0] at t
  exact t
end Masking

end IU863.Labels
end
