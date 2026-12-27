import IU891Turn

/-! A single graph for the answers at every finite history in the model.
    Number the rows by the length certified by the graph itself. -/

open IU823FO IU823FO.Address Classical
open InvariantsUniversality
open InvariantsUniversality.Internal884
  (MapOn History Strategy edge edge_iff op_spec nat_sub Sub ZF Follows)
noncomputable section

namespace IU891.ReverseAD

universe u
attribute [local instance] IU891.ReverseZF.structureOf IU891.ReverseZF.zf
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

variable {M : Model.{u}} {r h a b : M.obj} {f p q : Fn M} {n i : N M}

def boards (M : Model.{u}) := M.power (Internal884.prod M.omega M.omega)

theorem pair_mem {x y a b : M.obj} :
    M.mem (M.ordered x y) (Internal884.prod a b) ↔ M.mem x a ∧ M.mem y b :=
  Internal884.op_mem (x:=x) (y:=y) (a:=a) (b:=b)

theorem board_of_graph (g : Graph f r) : M.mem r (boards M) := by
  apply (M.power_spec _ _).mpr
  intro z hz
  obtain ⟨j,rfl⟩ := (g z).mp hz
  exact pair_mem.mpr ⟨j.ok,(f j).ok⟩

theorem board_of_seg (g : Seg f n h) : M.mem h (boards M) := by
  apply (M.power_spec _ _).mpr
  intro z hz
  obtain ⟨j,_,rfl⟩ := (g z).mp hz
  exact pair_mem.mpr ⟨j.ok,(f j).ok⟩

variable {Γ : Type u} {B : Ctx M Γ} {u : Γ → M.obj} {l : Γ → N M}

theorem left_fn (d : V B u) : FnV B (fun x => left (M:=M) (u x)) := by
  unfold FnV left ev
  fd

theorem right_fn (d : V B u) : FnV B (fun x => right (M:=M) (u x)) := by
  unfold FnV right ev
  fd

theorem segment_def (d : V B u) (k : Num B l) :
    D B (fun x => Seg (val M (u x)) (l x) (u x)) := by
  unfold Seg
  fd

/-- The length tag survives both encodings, also at the empty history. -/
def stamp (t : Prop) (h : M.obj) (n : N M) :=
  key t (left h) (right h) n

theorem stamp_def (t : Prop) (d : V B u) (k : Num B l) :
    Num B (fun x => stamp t (u x) (l x)) := by
  have hist := Num.history (left_fn d) (right_fn d) k
  unfold stamp key
  by_cases ht : t
  · simp only [ite_eq_left ht]
    exact k.cp hist
  · simp only [ite_eq_right ht]
    exact (k.cp hist).cp ((left_fn d).call k)

theorem empty_stamp (h : M.obj) : stamp True h (0 : N M) = cp 0 0 := by
  unfold stamp key
  rw [ite_true,hist_zero (inside_left h) (inside_right h)]

/-- A graph of answers is separated inside a fixed product. Only
    definability in the original membership syntax is used here. -/
def row (s : M.obj → N M → N M) (z : M.obj) :=
  ∃ h i, Seg (val M h) i h ∧ z = M.ordered h (s h i).v

theorem make_strategy (s : M.obj → N M → N M)
    (d : D (base M) (row s)) :
    ∃ S₀ : M.obj, Strategy S₀ ∧
      ∀ (h : M.obj) (i : N M), Seg (val M h) i h → edge S₀ h (s h i).v := by
  obtain ⟨s₀,g⟩ := IU823FO.sep (M:=M) (Internal884.prod (boards M) M.omega) d
  have spec (z : M.obj) : M.mem z s₀ ↔ row s z := by
    rw [g]
    refine ⟨And.right,fun k => ⟨?_,k⟩⟩
    obtain ⟨w,j,hj,rfl⟩ := k
    exact pair_mem.mpr ⟨board_of_seg hj,(s w j).ok⟩
  have at_h (w : M.obj) (j : N M) (hw : Seg (val M w) j w) :
      edge s₀ w (s w j).v := edge_mem.mpr ((spec _).mpr ⟨w,j,hw,rfl⟩)
  refine ⟨s₀,⟨?_,?_,?_⟩,at_h⟩
  · intro z hz
    obtain ⟨w,j,hw,hz'⟩ := (spec z).mp hz
    exact ⟨_,_,(history_iff w).mpr ⟨_,hw⟩,(s w j).ok,op_spec.mpr hz'⟩
  · intro w hw
    obtain ⟨j,hj⟩ := (history_iff w).mp hw
    exact ⟨_,at_h w j hj⟩
  · intro w x y hx hy
    obtain ⟨a,j,hj,ex⟩ := (spec _).mp (edge_mem.mp hx)
    obtain ⟨b,k,hk,ey⟩ := (spec _).mp (edge_mem.mp hy)
    obtain ⟨rfl,dx⟩ := IU823FO.op_inj (M:=M) ex
    obtain ⟨rfl,dy⟩ := IU823FO.op_inj (M:=M) ey
    obtain rfl := hj.length hk
    exact dx.trans dy.symm

end IU891.ReverseAD
