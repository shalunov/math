import IU881Mix
/-! One event witnesses invariance at every internal finite stage. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}


theorem unchangedD (I a H : M.obj) (t : Num A i) :
    D A (fun z => unchanged I a H (i z)) := by
  apply fairD
  intro Δ B l x e u
  apply fairD
  intro E C f y g v
  exact retainedD I a H (i:=fun z => i (l (f z))) (r:=fun z => x (f z))
    ((t.v.pull e).pull g) (u.v.pull g) v

theorem unchanged_all (ad : AD M) (ha : lists M I a)
    (h : ∀ i : N M, M.mem i.v I → masked I a H i) (n : N M) :
    unchanged I a H n :=
  D.ind (r:=unchanged I a H) (unchangedD I a H (Num.norm (V.root _)))
    (unchanged_zero I a H) (fun i => unchanged_step ad (erase_row ad ha h i)) n

theorem same_blocks (ad : AD M) (ha : lists M I a)
    (h : ∀ i : N M, M.mem i.v I → masked I a H i) :
    joint (fun x y => ∀ n, retained I a H n x y) := by
  let p := fun (i : N M) (z : Real M) => retained I a H i (frontTape z) (backTape z)
  have d : dataD p :=
    fun i z => retainedD I a H i (selectV (ev_in M) z) (selectV (odd_in M) z)
  exact fair_all ad d fun n =>
    (fubini ad (p:=retained I a H n) (retainedD I a H (Num.const n))).mpr
      (unchanged_all ad ha h n)

theorem independent_difference (ad : AD M) (h : varies M I a H) :
    joint (fun x y => value M I a H x ≠ value M I a H y) := by
  apply (fubini ad (p:=fun x y => value M I a H x ≠ value M I a H y)
    (fun x y => ((outputD _ _ _ x).eq (outputD _ _ _ y)).neg)).mpr
  apply (fair_true M).mono; intro x _
  have v : Fair M (fun y => ¬ value M I a H y = value M I a H x) := by
    apply (decide_tail ad (p:=fun y => value M I a H y = value M I a H x) ?_ ?_).resolve_left (h _)
    · exact fun y => (outputD _ _ _ y).eq (V.const _)
    · intro z w i u; unfold value; rw [vector_tail I a i u]; exact id
  exact v.mono fun _ e t => e t.symm

theorem finite_contradiction (ad : AD M) (ha : lists M I a) (fin : M.mem I M.omega)
    (h : ∀ i : N M, M.mem i.v I → masked I a H i) (v : varies M I a H) : False := by
  obtain ⟨z,d,e⟩ := realize ((independent_difference ad v).inter (same_blocks ad ha h))
  let n : N M := ⟨I,fin⟩
  apply d
  refine (e n).symm.trans ?_
  apply congrArg (read M H)
  apply maps_ext (vector_maps _ _ _) (vector_maps _ _ _)
  intro j hj
  have t : asN M j < n := by
    change M.mem (asN M j).v I
    rwa [norm_index ha hj]
  rw [vector_get _ _ hj,vector_get _ _ hj,row_mix,ite_eq_left t]

def escapes (M : Model.{u}) :=
  ∃ a H, lists M M.omega a ∧ Maps M (vectors M M.omega) (degrees M) H ∧
    joint (fun x y => value M M.omega a H x ≠ value M M.omega a H y ∧
      ∀ n, retained M.omega a H n x y)

theorem slice_or_escape (ad : AD M) (h : lostRow M) : failsSlice M ∨ escapes M := by
  by_cases g : failsSlice M
  · exact .inl g
  obtain ⟨I,a,H,ha,hh,v,d⟩ := h
  have t := fun i e => (single_position ad ha hh d (n:=i) e).resolve_left g
  rcases ha.1 with rfl|fin
  · exact .inr ⟨a,H,ha,hh,(independent_difference ad v).inter (same_blocks ad ha t)⟩
  · exact (finite_contradiction ad ha fin t v).elim

end IU881.Freeze
