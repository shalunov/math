module
public import StrictSupportClosed16
public import StrictFanToWedge16
@[expose] public section
noncomputable section
open Set Topology MvPolynomial
namespace EAC.ResultI.Phase15
open Return14 StrictCone Toric16.General16
variable {n q m:ℕ} {W:Set (Point n)}
theorem toric_support_upper (V:HExp q (n+1) m) (c:Vec m) (live:∃H,HEval V c H≠0)
    (sub:W⊆toricSupport V c):¬AtLeast W Prod.snd q:=by
  rintro ⟨s,dom⟩;apply chow_dimension V c live 0
  refine ⟨s.trans (Fin.succEmb n),?_⟩
  intro f hf van;apply dom _ hf;intro p wp
  have norm : Fin.cons 1 p.2∈normalizedChart (HSupport V c) 0:=by
    refine ⟨_,(sub wp).2.2,one_ne_zero,?_⟩;funext j;simp
  exact van _ norm

theorem intrinsic_model (cl:ClosedG W) (ir:Irred W) (fix:∃x,∀p∈W,p.1=x)
    (up:¬AtLeast W Prod.snd (q+1)):∃d≤q,Model W d:=by
  classical
  let P:=AtLeast W Prod.snd
  let d:=Nat.findGreatest P q
  obtain ⟨x,h⟩:=ir.1
  have seed:P 0:=by
    refine ⟨⟨Fin.elim0,fun {i}=>Fin.elim0 i⟩,?_⟩
    intro f hf hz t;exact (congrArg f (Subsingleton.elim t _)).trans (hz x h)
  have low:P d:=Nat.findGreatest_spec (Nat.zero_le q) seed
  refine ⟨d,Nat.findGreatest_le _,cl,ir,fix,low,?_⟩
  intro bad
  by_cases lt:d<q
  · have le:=Nat.le_findGreatest (P:=P) (Nat.succ_le_of_lt lt) bad;omega
  · have eq:d=q:=le_antisymm (Nat.findGreatest_le q) (le_of_not_gt lt)
    exact up (eq ▸ bad)
end EAC.ResultI.Phase15
end
