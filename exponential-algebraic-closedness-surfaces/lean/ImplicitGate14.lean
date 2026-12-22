module
public import SurfaceSigns14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.SurfaceSigns
open Polynomial SurfaceCount Product14
variable {α I J : Type} {U : Set (α → ℂ)} {n r : ℕ} {b : Bool}

theorem coeffExpr (p : MvPolynomial J ℝ) {v : α → J → ℝ} (hv : V b U v) :
    T b U (fun a => MvPolynomial.eval (v a) p) := by
  induction p using MvPolynomial.induction_on with
  | C d => simpa using (c (b := b) (U := U) d)
  | add p q hp hq => simpa only [map_add,T,Complex.ofReal_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul,MvPolynomial.eval_X,T,Complex.ofReal_mul] using hp.mul (hv i)

theorem valExpr (q : Equation I n) {x : α → I → ℝ} {z : α → Space (n+1)}
    (hx : V b U x) (hz : V b U z) : T b U (fun a => val q (x a,z a)) := by
  let v := fun a => Sum.elim (x a) (Fin.tail (z a))
  have hv : V b U v := by
    rintro (i|j)
    · exact hx i
    exact hz j.succ
  induction q using Polynomial.induction_on with
  | C p => simpa [val,sp,v] using coeffExpr p hv
  | add p q hp hq => simpa [val,sp,T] using hp.add hq
  | monomial m a ih =>
    simpa [val,sp,T,pow_succ,mul_assoc] using ih.mul (hz 0)

theorem regularFormat (q : Equation I n) : Format false (regular q) := by
  let U := joint (parameters I) (vars (n+1))
  have hx : V false U Prod.fst := fun i => .var (.inl ⟨_,⟨i,rfl⟩,rfl⟩)
  have hz : V false U Prod.snd := fun j => .var (.inr ⟨_,⟨j,rfl⟩,rfl⟩)
  exact (box_form hz).conj ((eq (valExpr q hx hz) (c 0)).conj (eq (valExpr q.derivative hx hz) (c 0)).neg)

theorem regular_dim (q : Equation I n) (x : I → ℝ) : DimLE n (regular q x) := by
  apply lower_of_empty
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  let p := sp q x (Fin.tail z)
  have hreg : z ∈ regular q x := interior_subset hz
  have hp : p ≠ 0 := by
    intro h
    apply hreg.2.2
    change ((derivative q).map _).eval _ = 0
    rw [← derivative_map]
    change p.derivative.eval _ = 0
    simp [h]
  let f := fun y : ℝ => Local.put y (Fin.tail z)
  have hc : Continuous f := Continuous.finCons (A := fun _ : Fin (n+1) => ℝ)
    continuous_id continuous_const
  have sub : f ⁻¹' interior (regular q x) ⊆ {y | p.IsRoot y} := by
    intro y hy
    exact (interior_subset hy : f y ∈ regular q x).2.1
  have e : f (z 0) = z := Fin.cons_self_tail z
  have hi := interior_maximal sub (isOpen_interior.preimage hc)
    (show f (z 0) ∈ interior (regular q x) by rwa [e])
  obtain ⟨a,d,had,hs⟩ := isOpen_interior.exists_Ioo_subset (show (interior {y | p.IsRoot y}).Nonempty from ⟨_,hi⟩)
  exact Ioo_infinite had ((finite_setOfPred_isRoot hp).subset (hs.trans interior_subset))

/-- It suffices to chart regular vertical zeros of ONE fixed polynomial in
(parameter variables, two base variables, height). No coefficient bound or
uniform lower bound on the nonzero vertical derivative is imposed. -/
def ImplicitGate (r : ℕ) :=
  ∀ {I : Type} [Fintype I] (q : Equation I 2), ∃ K B : ℕ, ∀ x, cover 2 r K B (regular q x)

theorem implicit_of_surface (h : SurfaceAtlas false r) : ImplicitGate r := by
  intro I f q
  let A := Set.range (regular q)
  have hf : Family false A := ⟨I,f,regular q,regularFormat q,fun _ hx => hx⟩
  obtain ⟨K,B,hh⟩ := h A hf (by rintro _ ⟨x,rfl⟩; exact regular_dim q x)
    (by rintro _ ⟨x,rfl⟩ z hz; exact hz.1)
  exact ⟨K,B,fun x => hh _ (mem_range_self x)⟩

theorem graph_of_implicit (h : ImplicitGate r) : GraphGate false r := by
  classical
  intro I _ g hg
  obtain ⟨s,hs⟩ := simple_cover hg
  choose k b H using fun i : s => h i.val
  obtain ⟨B,hB⟩ := Finite.bddAbove_range b
  refine ⟨Fintype.card (Σ i : s, Fin (k i)),B,fun x => ?_⟩
  refine gather (k := k) (fun i : s => regular i.val x) (fun i =>
    increase (H i x) (hB (mem_range_self i))) ?_
  intro z hz
  obtain ⟨q,hq,he⟩ := hs x z hz
  exact ⟨⟨q,hq⟩,he⟩

theorem implicit_iff (hr : 0 < r) : SurfaceAtlas false r ↔ ImplicitGate r :=
  ⟨implicit_of_surface,fun h => (semi_surface_iff hr).mpr (graph_of_implicit h)⟩

end EAC.ResultI.Count.HP.Uniform.SurfaceSigns
end
