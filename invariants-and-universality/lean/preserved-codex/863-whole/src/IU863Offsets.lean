import IU863Reindex
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 4400

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels.Walsh
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}
variable {n m l : N M}
open Masking Vote


def slide (p : N M) := iter p (fun _ v => inc v)
def phase (n i : N M) := lo (div2 (slide (lo i) n))
def twist (n : N M) (u a : Real M) :=
  tape (fun i => bx (bit a i) (bit u (phase n i)))

theorem slideD (d : Num A i) (e : Num A j) : Num A (fun t => slide (i t) (j t)) :=
  Num.iter (s:=fun _ _ x => inc x) d e
    ((FnV.fixed (inc_comp (o:=id) Computes.ident).1).call (Num.norm (V.last _)))
theorem phaseD (d : Num A i) (e : Num A j) : Num A (fun t => phase (i t) (j t)) :=
  ((FnV.fixed (compDiv (M:=M) id).1).call (slideD e.lo d)).lo
theorem incStep (M : Model.{u}) : Step (M:=M) (fun _ x => inc x) :=
  fun _ t => (FnV.fixed (inc_comp (o:=id) Computes.ident).1).call t
theorem slide_zero (i : N M) : slide i 0 = i := iter_zero _ (incStep M)
theorem slide_s (i n : N M) : slide i (S n) = slide (inc i) n := by
  apply D.ind (r:=fun n => slide i (S n) = slide (inc i) n) _ _ _ n
  · repeat' first | with_reducible apply slideD | jl1
  · rw [slide_zero,slide,iter_succ _ (incStep M),iter_zero _ (incStep M)]
  intro j e
  unfold slide at *
  rw [iter_succ _ (incStep M),iter_succ (inc i) (incStep M),e]

theorem twistD (n : Num A i) (p : RV A x) (q : RV A y) :
    RV A (fun t => twist (i t) (x t) (y t)) :=
  let z := Num.norm (V.last A)
  FnV.tape (t:=fun t j => bx (bit (y t) j) (bit (x t) (phase (i t) j)))
    ((bitD q.up z).bx (bitD p.up (phaseD n.up z)))

theorem twist_bit (n : N M) (u a : Real M) (i : N M) :
    bit (twist n u a) i = bx (bit a i) (bit u (phase n i)) := by
  have h : Inside (fun j => bx (bit a j) (bit u (phase n j))) := by
    apply graph_exists
    let t := Num.norm (V.root M)
    exact (bitD (RV.const _) t).bx (bitD (RV.const _) (phaseD (Num.const _) t))
  rw [twist,h.bit_tape]
  rcases IU863.Readout.bit_cases a i with g|g <;>
    rcases IU863.Readout.bit_cases u (phase n i) with k|k <;> simp [g,k,bx,nz]

theorem twist_twice (n : N M) (u a : Real M) : twist n u (twist n u a) = a := by
  apply Real.by_bit; intro i
  rw [twist_bit,twist_bit,bxlaw,bit_bool]

theorem twist_agree (n : N M) (u : Real M) (a b : Real M) (v : Agree a b m) :
    Agree (twist n u a) (twist n u b) m := by
  intro i h; rw [twist_bit,twist_bit,v _ h]

theorem original (a u : Real M) : mask (join a u) = join (twist 0 u a) u := by
  rw [mask,right_join]
  apply congrArg (fun x => join x u)
  apply Real.by_bit; intro i
  rw [mix_bit,left_join,right_join,twist_bit,phase,slide_zero,Masking.row]

theorem equivariant (n j : N M) (a u : Real M) :
    move j (join (twist n u a) u) = join (twist (S n) u (roll j a)) u := by
  rw [move,right_join,left_join]
  apply congrArg (fun x => join x u)
  apply Real.by_bit; intro i
  rw [roll_bit,twist_bit,twist_bit,roll_bit,phase,phase,up,lo_cp,slide_s]

theorem twistMass {F : Real M → Z M} (n : N M) (u : Real M)
    (d : ZR F) (v : Flat m F) :
    mass m (fun a => F (twist n u a)) = mass m F :=
  massPerm (fun _ _ _ p => twistD (Num.const _) (RV.const _) p)
    (twist_twice _ _) (twist_agree _ _) d v
end IU863.Labels.Walsh
end
