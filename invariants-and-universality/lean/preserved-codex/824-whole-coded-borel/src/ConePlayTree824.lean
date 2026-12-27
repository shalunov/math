import ConePlayLoop824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3900000
set_option maxRecDepth 5500
open IU16410 IU823FO IU821FO IU8111 IU8111DC.Packed IU824Pick
noncomputable section
namespace Brief824.Degree.ConeMachine
open Syntax Run Relative
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {a : Γ → Real M} {i : Γ → N M}

def branch (x : Real M) (i d : N M) := plus (ev d) (bit x i)
def node (x : Real M) := iter 1 (branch x)

theorem branchStep (x : Real M) : Step (branch x) :=
  fun i d => (d.add d).add ((FnV.fixed (bitIn x)).call i)

theorem nodeD (x : RV A a) (n : Num A i) : Num A (fun z => node (a z) (i z)) := by
  let d := Num.norm (V.last A.up)
  exact Num.iter (s:=fun z => branch (a z)) (Num.const 1) n
    ((d.add d).add (x.up.up.bit.call (Num.norm (V.last A)).up))

theorem node0 (x : Real M) : node x 0 = 1 := iter_zero _ (branchStep x)
theorem nodeS (x : Real M) (n : N M) :
    node x (S n) = plus (ev (node x n)) (bit x n) := iter_succ _ (branchStep x) _

theorem bits (x : Real M) (n : N M) : bit x n = 0 ∨ bit x n = 1 := by
  unfold bit
  split <;> simp

theorem node_split (x : Real M) (n : N M) :
    div2 (node x (S n)) = cp (node x n) (bit x n) := by
  rw [nodeS]
  rcases bits x n with t|t
  · rw [t,p0,div_even]
  · rw [t,show (1 : N M) = S 0 from rfl,ps,p0,div_odd]
    rfl

theorem nonzero (x : Real M) (n : N M) : node x n ≠ 0 := by
  apply D.ind (r:=fun i => node x i ≠ 0) _ _ _ n
  · exact ((nodeD (RV.const _) (Num.norm (V.root _))).eq (Num.const _)).neg
  · rw [node0]; exact nz
  intro i ih e
  have t := node_split x i
  rw [e,← ev0,div_even] at t
  exact ih (by simpa only [lo_cp] using congrArg lo t.symm)

theorem nonroot (x : Real M) (n : N M) : node x (S n) ≠ 1 := by
  intro e
  have t := node_split x n
  rw [e,show (1 : N M) = S (ev 0) from by rw [ev0]; rfl,div_odd] at t
  exact nonzero x n (by simpa only [lo_cp] using congrArg lo t.symm)

theorem node_inj (x y : Real M) (n m : N M) (e : node x n = node y m) :
    n = m ∧ Agree x y n := by
  apply D.ind (r:=fun i => ∀ j, node x i = node y j → i = j ∧ Agree x y i) _ _ _ n m e
  · apply D.allN
    let i := (Num.norm (V.root M)).up
    let j := Num.norm (V.last (base M))
    exact ((nodeD (RV.const _) i).eq (nodeD (RV.const _) j)).imp
      ((i.eq j).and (agreeD (RV.const _) (RV.const _) i))
  · intro j t
    rcases casesN j with rfl|⟨k,rfl⟩
    · exact ⟨rfl,fun _ l => False.elim (lt0 _ l)⟩
    · exact False.elim (nonroot y k (t.symm.trans (node0 x)))
  intro i ih j t
  rcases casesN j with rfl|⟨k,rfl⟩
  · exact False.elim (nonroot x i (t.trans (node0 y)))
  have a := (node_split x i).symm.trans ((congrArg div2 t).trans (node_split y k))
  have b := congrArg lo a
  have c := congrArg hi a
  simp only [lo_cp,hi_cp] at b c
  obtain ⟨rfl,u⟩ := ih k b
  refine ⟨rfl,?_⟩
  intro l d
  rcases ltS.mp d with rfl|s
  · exact c
  exact u l s
end Brief824.Degree.ConeMachine
