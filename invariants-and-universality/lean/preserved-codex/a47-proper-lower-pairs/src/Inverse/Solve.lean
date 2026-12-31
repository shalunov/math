import FirstJump.Internal.Shifted.Adjoin
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

/-- Solve triangular computations inside the model. The query at n may
read the entire table of answers strictly before n. -/
theorem solve (u : Inside f) (v : Computes o a)
    (g : ∀ i, f i = a (cp i (IU823FO.tab i f))) : Computes o f := by
  let step := fun i w => cp (a (cp i (cp i w))) w
  have t : Step step := fun i w => ((FnV.fixed v.1).call (i.cp (i.cp w))).cp w
  have y (n) : iter 0 step n = stack f n := by
    apply D.ind (r:=fun n => iter 0 step n = stack f n) _ _ _ n
    · obtain ⟨r,e⟩ := u.repr
      obtain ⟨s,h⟩ := v.1.repr
      unfold step stack
      rw [e,h]
      fw
    · unfold stack
      rw [iter_zero _ t,iter_zero _ (show Step (fun i w => cp (f i) w) from
        fun i w => ((FnV.fixed u).call i).cp w)]
    intro k d
    rw [iter_succ _ t,d,stack_s u]
    exact congrArg (fun b => cp b (stack f k)) (g k).symm
  have c : Computes o (stack f) := by
    refine Computes.cong (b:=stack f) (Computes.loop (s:=fun _ => step) ident (kon 0) ?_) y
    exact (v.ap (ident.right.left.pair (ident.right.left.pair ident.right.right))).pair ident.right.right
  exact (v.ap (ident.pair (ident.pair c))).cong fun i => (g i).symm

def toggle (X Y : Real M) : Real M := tape (fun i => bx (bit X i) (bit Y i))

theorem toggleD (u : RV A x) (v : RV A y) : RV A (fun z => toggle (x z) (y z)) :=
  FnV.tape (t:=fun z n => bx (bit (x z) n) (bit (y z) n))
    ((u.up.bit.call (Num.norm (V.last A))).bx (v.up.bit.call (Num.norm (V.last A))))

theorem toggle_bit (X Y : Real M) (n : N M) :
    bit (toggle X Y) n = bx (bit X n) (bit Y n) := by
  have p : Inside (fun i => bx (bit X i) (bit Y i)) :=
    graph_exists (((FnV.fixed (bitIn X)).call (Num.norm (V.root M))).bx
      ((FnV.fixed (bitIn Y)).call (Num.norm (V.root M))))
  rw [toggle,p.bit_tape,IU823FO.bx]
  by_cases a : bit X n = 0 <;> by_cases b : bit Y n = 0 <;> simp [a,b]

theorem toggle_cancel (X Y : Real M) : toggle (toggle X Y) Y = X := by
  apply Real.by_bit
  intro i
  rw [toggle_bit,toggle_bit,bxlaw,bit_bool]

theorem toggle_comm (X Y : Real M) : toggle X Y = toggle Y X := by
  apply Real.by_bit
  intro i
  rw [toggle_bit,toggle_bit,bxc]

theorem toggle_le (u : TLe X T) (v : TLe Y T) : TLe (toggle X Y) T :=
  (Computes.bx u v).cong fun n => (toggle_bit X Y n).symm

theorem toggle_local (h : Agree X Y n) (Z : Real M) : Agree (toggle X Z) (toggle Y Z) n := by
  intro i l
  rw [toggle_bit,toggle_bit,h i l]

end Inverse
