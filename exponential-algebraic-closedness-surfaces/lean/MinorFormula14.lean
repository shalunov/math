module
public import MinorInverse14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Minor14
open Geo Generic14 SurfaceCount SurfaceSigns
variable {I J α : Type} {m p n : ℕ} {b : Bool}

theorem graph_const (v : ℝ) : SliceGraph b (fun (_ : I → ℝ) (_ : Space p) => v) :=
  fun _ _ hy => eq (c v) hy

theorem graph_combine {f g : (I → ℝ) → Space p → ℝ} {op : ℝ → ℝ → ℝ}
    (hf : SliceGraph b f) (hg : SliceGraph b g)
    (hop : ∀ {α : Type} {U : Set (α → ℂ)} {a c : α → ℝ}, T b U a → T b U c → T b U (fun t => op (a t) (c t))) :
    SliceGraph b (fun x v => op (f x v) (g x v)) := by
  intro α U x z y hx hz hy
  apply plugValue hf hx hz (fun t a => op a (g (x t) (z t)) = y t)
  apply plugValue hg (wv hx) (wv hz) (fun a v => op (Local.readV a.2 0) v = y a.1)
  exact eq (hop (w (fresh b U)) (fresh b _)) (w (w hy))

theorem graph_sum {f : J → (I → ℝ) → Space p → ℝ} (s : Finset J) (hf : ∀ j, SliceGraph b (f j)) :
    SliceGraph b (fun x v => ∑ j ∈ s, f j x v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty];exact graph_const 0
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    apply graph_combine (hf j) ih
    intro α U a c ha hc
    simpa only [T,Complex.ofReal_add] using ha.add hc

theorem graph_prod {f : J → (I → ℝ) → Space p → ℝ} (s : Finset J) (hf : ∀ j, SliceGraph b (f j)) :
    SliceGraph b (fun x v => ∏ j ∈ s, f j x v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty];exact graph_const 1
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    apply graph_combine (hf j) ih
    intro α U a c ha hc
    simpa only [T,Complex.ofReal_mul] using ha.mul hc

theorem extend_graph {f : (I → ℝ) → Space p → Space n}
    (hf : ∀ j, SliceGraph b (fun x z => f x z j)) (j : Fin p ⊕ Fin n) :
    SliceGraph b (fun x => extend (f x) j) := by
  rcases j with j|j
  · exact fun _ hz hy => eq (hz j) hy
  exact hf j

theorem det_graph {f : (I → ℝ) → Space p → Space n} (hf : ∀ j, SliceGraph b (fun x z => f x z j)) (s : Index p n) :
    SliceGraph b (fun x z => (matrixAt (f x) z s).det) := by
  classical
  simp only [Matrix.det_apply']
  apply graph_sum
  intro σ
  apply graph_combine (graph_const _) (graph_prod (f := fun i x z => matrixAt (f x) z s (σ i) i)
    Finset.univ (fun i => deltaForm (f := fun x => extend (f x) (s (σ i))) (extend_graph hf (s (σ i))) i))
  intro α U a c ha hc
  simpa only [T,Complex.ofReal_mul] using ha.mul hc

theorem wins_format {f : (I → ℝ) → Space p → Space n} (hf : ∀ j, SliceGraph b (fun x z => f x z j)) (s : Index p n) :
    Format b (fun x => {z | Wins (f x) z s}) := by
  apply format_of
  intro α U x z hx hz
  apply Form.all
  intro t
  apply plugValue (f := fun x z => (matrixAt (f x) z t).det) (det_graph hf t) hx hz (fun a v => |v| ≤ |(matrixAt (f (x a)) (z a) s).det|)
  apply plugValue (f := fun x z => (matrixAt (f x) z s).det) (det_graph hf s) (wv hx) (wv hz) (fun a v => |Local.readV a.2 0| ≤ |v|)
  exact Tame14.abs_compare (w (fresh b U)) (fresh b _)
end EAC.ResultI.Count.HP.Uniform.Minor14
end
