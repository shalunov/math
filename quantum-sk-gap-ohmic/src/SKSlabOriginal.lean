module

public import Next17
public import SKR102OriginalLabeledSpinOperator
public import SKSlabDomain
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

@[expose] public section


noncomputable section
open Micro Set Filter MeasureTheory
open SK.Next17 SK.PhysicalRenewal.Mehl
open scoped InnerProductSpace lp ENNReal Classical Topology
namespace SK.Slab18
set_option maxHeartbeats 1200000

theorem ham_selfAdjoint {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (b : HilbertBasis I ℝ E) (d : I → ℝ) : IsSelfAdjoint (ham b d) := by
  let H := ham b d
  have dense : Dense (H.domain : Set E) := domain_dense b d
  have hs : H.IsFormalAdjoint H := fun x y => graph_symm (ham_graph b d x) (ham_graph b d y)
  have hG (z : H.adjoint.domain) : graph b d z (H.adjoint z) := by
    apply (graph_adjoint b d _ _).mpr
    intro x v hx
    let u : H.domain := ⟨x,v,hx⟩
    have hu : H u = v := graph_unique (ham_graph b d u) hx
    rw [←hu]
    exact ((LinearPMap.adjoint_isFormalAdjoint dense).symm u z).symm
  apply LinearPMap.isSelfAdjoint_def.mpr
  refine le_antisymm ?_ (LinearPMap.IsFormalAdjoint.le_adjoint dense hs)
  refine ⟨fun x h => ⟨_,hG ⟨x,h⟩⟩,?_⟩
  intro x y h
  have hx := hG x
  rw [h] at hx
  exact graph_unique hx (ham_graph b d y)

variable {n m : ℕ}

def insert (n m : ℕ) (Γ : ℝ) : Space n m →L[ℝ] Space n m :=
  r102OriginalTransverseInsertion Γ

theorem insert_at (Γ : ℝ) (u : Space n m) (x : Cube n) (p : Occ n m) :
    insert n m Γ u (x,p) = Γ * ∑ i : Fin n, u (flip i x,p) := by
  simp only [insert,r102OriginalTransverseInsertion,smul_apply,sum_apply,
    lp.coeFn_smul,lp.coeFn_sum,Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
  rfl

theorem coord_insert (Γ β : ℝ) (g : Sample n) (a w : Fin (m+1) → ℝ) (c : ℝ)
    (u : Space n m) (x : Cube n) (p : Occ n m) :
    coord Γ β g a w c u x p = coord 0 β g a w c u x p - insert n m Γ u (x,p) := by
  rw [insert_at]
  unfold coord
  ring

def entry (x : Cube n) (p : Occ n m) : Space n m →L[ℝ] ℝ :=
  lp.evalCLM ℝ (fun _ : Index n m => ℝ) 2 (x,p)

def row (β : ℝ) (g : Sample n) (a w : Fin (m+1) → ℝ) (c : ℝ)
    (x : Cube n) (p : Occ n m) : Space n m →L[ℝ] ℝ :=
  (energy g x + ∑ j : Mode n m, w j.2 * (p j : ℝ)) • entry x p +
  ∑ j : Mode n m,
    (signed (x j.1)*Next17.coupling β (a j.2) (w j.2)*(if j.2=0 then c else 1)) •
    (Real.sqrt (p j : ℝ) • entry x (Function.update p j (p j-1)) +
     Real.sqrt ((p j : ℝ)+1) • entry x (Function.update p j (p j+1)))

theorem row_at (β : ℝ) (g : Sample n) (a w : Fin (m+1) → ℝ) (c : ℝ)
    (x : Cube n) (p : Occ n m) (v : Space n m) :
    row β g a w c x p v = coord 0 β g a w c v x p := by
  simp only [row,coord,smul_apply,add_apply,sum_apply,smul_eq_mul,zero_mul,sub_zero]
  rfl

theorem row_on_domain (Γ β : ℝ) (g : Sample n) (a w : Fin (m+1) → ℝ) (c : ℝ)
    (b : Frame17 n m) (d : Index n m → ℝ)
    (frozen : ∀ i x p, coord 0 β g a w c (b i) x p = d i * b i (x,p))
    {u v : Space n m} (h : graph b d u (v + insert n m Γ u))
    (x : Cube n) (p : Occ n m) : coord Γ β g a w c u x p = v (x,p) := by
  have r := graph_row b d (row β g a w c x p) (entry x p)
    (fun i => (row_at _ _ _ _ _ _ _ _).trans (frozen i x p)) h
  rw [row_at] at r
  change _ = v (x,p) + insert n m Γ u (x,p) at r
  rw [coord_insert,r,add_sub_cancel_right]

theorem index_infinite (hn : 0 < n) (m : ℕ) : Infinite (Index n m) := by
  let j : Mode n m := (⟨0,hn⟩,0)
  let f (i : ℕ) : Index n m := (fun _ => false,fun _ => i)
  exact Infinite.of_injective f (fun _ _ h => congrArg (fun p : Index n m => p.2 j) h)

/-- Every assertion is on the fixed full product space and the same time
variable. The interaction and transverse insertion are independent of
the spectral choice within degenerate subspaces. -/
theorem original_evolution (hn : 0<n) (Γ β : ℝ) (g : Sample n)
    (a w : Fin (m+1) → ℝ) (c : ℝ)
    (b : Frame17 n m) (d : Index n m → ℝ) {A : ℝ} (ha : 0≤A) (lo : ∀ i, -A ≤ d i)
    (frozen : spectral 0 β g a w c b d) :
    ∃ (u : Frame17 n m) (e : Index n m → ℝ) (l : ∀ j, -(A+‖insert n m Γ‖) ≤ e j),
      let T := spectralOrbit u e l
      let F := spectralOrbit b d lo
      spectral Γ β g a w c u e ∧ IsSelfAdjoint (ham u e) ∧ IsSelfAdjoint (ham b d) ∧
      (ham u e).domain = (ham b d).domain ∧
      (∀ x y, graph u e x y ↔ graph b d x (y+insert n m Γ x)) ∧
      (∀ x : (ham u e).domain, ∀ s p, ham u e x (s,p) = coord Γ β g a w c x s p) ∧
      (∀ x, T 0 x = x) ∧
      (∀ t s, 0 ≤ t → 0 ≤ s → (T t).comp (T s) = T (t+s)) ∧
      (∀ x, Continuous (fun t => T t x)) ∧
      (∀ x t, 0 ≤ t → T t x = F t x + ∫ s in 0..t, F (t-s) (insert n m Γ (T s x))) := by
  have : Infinite (Index n m) := index_infinite hn m
  have sym : (insert n m Γ).IsSymmetric :=
    (r102_original_transverse_insertion_selfAdjoint (n:=n) (J:=Mode n m) Γ).isSymmetric
  obtain ⟨u,e,l,eq,tr,dom,h,_,zero,add,cont,duh⟩ :=
    heat_perturbation b d (insert n m Γ) sym ha lo frozen.2.1
  refine ⟨u,e,l,⟨⟨_,l⟩,tr,?_⟩,ham_selfAdjoint u e,ham_selfAdjoint b d,dom,h,?_,zero,add,cont,duh⟩
  · intro i x p
    exact row_on_domain Γ β g a w c b d frozen.2.2 ((h _ _).mp (on_basis u e i)) x p
  · intro x s p
    exact (row_on_domain Γ β g a w c b d frozen.2.2 ((h _ _).mp (ham_graph u e x)) s p).symm
end SK.Slab18

-- REPORTS
#check SK.Slab18.ham_selfAdjoint
#print axioms SK.Slab18.ham_selfAdjoint
#check SK.Slab18.insert_at
#print axioms SK.Slab18.insert_at
#check SK.Slab18.coord_insert
#print axioms SK.Slab18.coord_insert
#check SK.Slab18.row_at
#print axioms SK.Slab18.row_at
#check SK.Slab18.row_on_domain
#print axioms SK.Slab18.row_on_domain
#check SK.Slab18.index_infinite
#print axioms SK.Slab18.index_infinite
#check SK.Slab18.original_evolution
#print axioms SK.Slab18.original_evolution
