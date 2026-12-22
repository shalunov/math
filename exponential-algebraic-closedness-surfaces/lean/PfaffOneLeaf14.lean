module
public import PfaffTransverse14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open EAC.ResultI.Count.HP.Uniform Uniform.Generic14 Uniform.SurfaceCount Uniform.SurfaceSigns
variable {I : Type} {n : ℕ}
def firstN (w : Space (n+2)) : Space n := fun i=>w (i.castAdd 2)
def lastTwo (w : Space (n+2)) : Space 2 := fun i=>w (i.natAdd n)
def graphLine (e : Bool) (n : ℕ) : Set (Space (n+2)) := {w|lastTwo w 1=value e (lastTwo w 0)}
theorem graph_cuts (e : Bool) (n : ℕ) : CutPieces (fun _:Unit=>graphLine e n) := by
  induction n with
  | zero =>
    let p : Fin 2 →Circuit.Code Unit := ![.var none,.unary e (.var none)]
    have equal : (fun _:Unit=>graphLine e 0) = trace p := by
      funext x;ext w;constructor
      · intro h
        refine ⟨w 0,?_⟩;funext i;fin_cases i
        · rfl
        exact h.symm
      rintro ⟨t,rfl⟩;rfl
    rw [equal];intro I inst F hf;exact trace_cuts p hf
  | succ n ih =>
    have equal : (fun _:Unit=>graphLine e (n+1)) = cylinder (fun _:Unit=>graphLine e n) := by
      funext x;ext w
      change w (Fin.natAdd (n+1) 1)=value e (w (Fin.natAdd (n+1) 0)) ↔
        w (Fin.natAdd n 1).succ=value e (w (Fin.natAdd n 0).succ)
      have eq (i : Fin 2) : Fin.natAdd (n+1) i=(Fin.natAdd n i).succ := Fin.ext (by simp;omega)
      rw [eq,eq]
    rw [equal];intro I inst F hf;exact cylinder_closed ih hf

theorem firstN_cont : Continuous (firstN (n:=n)) := continuous_pi (fun i=>continuous_apply _)
theorem one_leaf_pieces [Fintype I] (e : Bool) {D:(I→ℝ)→Set (Space n)} (hD : Format false D)
    {X Y : (I→ℝ)→Space n→ℝ} (hX : SliceGraph false X) (hY : SliceGraph false Y) :
    ∃K,∀q,PieceCover K {z∈D q|Y q z=value e (X q z)} := by
  let F (q:I→ℝ) := {w:Space (n+2)|firstN w∈D q ∧ X q (firstN w)=lastTwo w 0 ∧ Y q (firstN w)=lastTwo w 1}
  have hF : Format false F := by
    apply format_of;intro α U x w hx hw
    have zz : V false U (fun a=>firstN (w a)) := fun j=>hw (j.castAdd 2)
    exact (evalFormat hD hx zz).conj ((hX hx zz (hw _)).conj (hY hx zz (hw _)))
  obtain ⟨K,H⟩ := graph_cuts e n hF
  refine ⟨K,fun q=>?_⟩
  have c := pieces_image (H () q) firstN_cont.continuousOn
  convert! c using 1
  ext w;constructor
  · rintro ⟨hw,ok⟩
    let y : Space 2 := ![X q w,Y q w]
    let p : Space (n+2) := Fin.append w y
    have a : firstN p=w := funext (Fin.append_left w y)
    have d : lastTwo p=y := funext (Fin.append_right w y)
    refine ⟨p,⟨?_,?_,?_,?_⟩,a⟩
    · change lastTwo p 1=value e (lastTwo p 0);rw [d];exact ok
    · exact a.symm ▸ hw
    · rw [a,d];rfl
    rw [a,d];rfl
  rintro ⟨z,⟨h,hd,x,y⟩,rfl⟩
  exact ⟨hd,y.trans (h.trans (congrArg (value e) x.symm))⟩
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
