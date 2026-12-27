import IU851Join
import IU845Nat
open IU823FO IU16410 Classical
noncomputable section
namespace IU851.Join
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def basis (M : Model.{u}) : IU845.Base M.obj := ⟨host M,M.omega,sameOmega M⟩
abbrev Nat845 (M : Model.{u}) := IU845.N (basis M)
def num (n : N M) : Nat845 M := ⟨n.v,n.ok⟩
def out (n : Nat845 M) : N M := ⟨n.val,n.mem⟩

theorem plus_card (i j : N M) : IU845.Add M.omega i.v j.v (plus i j).v := by
  apply D.ind (r:=fun n => IU845.Add M.omega i.v n.v (plus i n).v) _ _ _ j
  · apply predD (P:=fun v : Fin 2 → M.obj => IU845.Add M.omega i.v (v 0) (v 1))
      (IU845.dAdd (IU845.atomParam _) (IU845.atomParam _) (IU845.atomVar 0) (IU845.atomVar 1))
      (fun x => ![(asN M x).v,(plus i (asN M x)).v])
    intro k
    refine Fin.cases ?_ (fun l => ?_) k
    · exact (Num.norm (V.root M)).v
    rw [Subsingleton.elim l 0]
    exact ((Num.const i).add (Num.norm (V.root M))).v
  · rw [p0]
    exact (host M).addEmpty i.ok M.empty_spec
  intro n h
  rw [ps]
  exact h.up (host M) (sameOmega M) (succ845 _) (succ845 _)

theorem times_card (i j : N M) : IU845.Mul M.omega i.v j.v (times M i j).v := by
  have s : Step (fun _ k => plus k i) := fun _ k => k.add (Num.const _)
  apply D.ind (r:=fun n => IU845.Mul M.omega i.v n.v (times M i n).v) _ _ _ j
  · apply predD (P:=fun v : Fin 2 → M.obj => IU845.Mul M.omega i.v (v 0) (v 1))
      (IU845.dMul (IU845.atomParam _) (IU845.atomParam _) (IU845.atomVar 0) (IU845.atomVar 1))
      (fun x => ![(asN M x).v,(times M i (asN M x)).v])
    intro k
    refine Fin.cases ?_ (fun l => ?_) k
    · exact (Num.norm (V.root M)).v
    rw [Subsingleton.elim l 0]
    exact (Num.iter (s:=fun _ _ k => plus k i) (Num.const 0) (Num.norm (V.root M))
      ((Num.norm (V.last _)).add (Num.const i))).v
  · unfold times
    rw [iter_zero _ s]
    exact (host M).mulEmpty i.v (0 : N M).ok M.empty_spec
  intro n h
  unfold times
  rw [iter_succ _ s]
  exact h.up (host M) (succ845 _) (plus_card _ _)

theorem num_add (i j : N M) : num (plus i j) = num i + num j :=
  IU845.N.ext ((plus_card i j).unique (host M) (sameOmega M) (IU845.N.plus _ _))
theorem num_mul (i j : N M) : num (times M i j) = num i * num j :=
  IU845.N.ext ((times_card i j).unique (host M) (sameOmega M) (IU845.N.times _ _))
theorem num_zero (M : Model.{u}) : num (0 : N M) = 0 :=
  IU845.N.ext ((host M).emptyEq M.empty_spec IU845.N.zero)
theorem num_one (M : Model.{u}) : num (1 : N M) = 1 := by
  change num (S 0 : N M) = IU845.N.suc 0
  rw [←num_zero M]
  exact IU845.N.ext ((host M).succEq (succ845 _) (IU845.N.succ _))

end IU851.Join
