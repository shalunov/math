import DyadicEvents
import DyadicFinite
import DyadicDouble
import DyadicLift

/-! Finite-window budgets, including the geometric budget on an
arbitrary initial segment of the model's naturals. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
variable {I R W A B H F K L n m k : V}
include h

/-- Cancel the tag factor using internal finiteness. -/
theorem dyadic_halves (finite : h.DFin H)
    (cover : ∀ x, M.E x F → M.E x A ∨ M.E x B)
    (a : M.DPrice (M.succ k) A H) (b : M.DPrice (M.succ k) B H) :
    M.DPrice k F H := by
  obtain ⟨_,inj⟩ := h.dprice_double cover a b
  have bits : h.DFin M.two := h.df_nat (h.ind.2 _ (h.ind.2 _ h.ind.1))
  exact h.dprice_iff.mpr (h.dyadic_cancel finite bits ⟨_,h.zero_bit⟩ inj)

/-- All assignments on the difference L minus K form a common nonempty
factor on the two sides of the lifted injection. -/
theorem dyadic_pullback (dK : h.DFin K) (dL : h.DFin L) (s : M.Sub K L)
    (b : M.Sub B (h.space K M.two))
    (ext : ∀ x y, M.E x B → M.IsFun y L M.two → M.Sub x y → M.E y F)
    (price : M.DPrice k F (h.space L M.two)) :
    ∃ g, M.Injects g (h.prod (h.space k M.two) B) (h.space K M.two) := by
  obtain ⟨_,inj⟩ := h.dprice_iff.mp price
  obtain ⟨T,_,st,lift⟩ := h.dyadic_lift s b ext inj
  obtain ⟨t,ft,_⟩ := h.const_fun T h.zero_bit
  exact h.dyadic_cancel (h.df_space dK) (h.df_space (h.df_sub dL st))
    ⟨t,h.space_iff.mpr ft⟩ lift

theorem dyadic_binary_bank (hm : M.E m M.N) (cells : M.Cells I m L)
    (codes : ∀ i U, M.E i M.N → (M.App W i U ↔ U = A ∨ U = B))
    (a : M.Cheap I R (M.succ k) A) (b : M.Cheap I R (M.succ k) B)
    (bank : M.DBank (h.space L M.two) R W m M.zero F) :
    M.DPrice k F (h.space L M.two) := by
  obtain ⟨X,hx⟩ := h.inside_exists (h.space L M.two) R A
  obtain ⟨Y,hy⟩ := h.inside_exists (h.space L M.two) R B
  have priceX := h.dprice_iff.mpr (h.cheap_iff.mp a _ hm _ cells _ hx)
  have priceY := h.dprice_iff.mpr (h.cheap_iff.mp b _ hm _ cells _ hy)
  refine h.dyadic_halves (h.df_space (h.df_cells hm cells)) ?_ priceX priceY
  intro x xf
  obtain ⟨xh,i,U,im,_,iu,cyl⟩ := (bank _).mp xf
  rcases (codes _ _ ((h.nat_props hm).1 _ im)).mp iu with rfl|rfl
  · exact .inl ((hx x).mpr ⟨xh,cyl⟩)
  · exact .inr ((hy x).mpr ⟨xh,cyl⟩)

/-- The tail starting at n has budget k+n. Its first open and its remaining
tail each have budget k+n+1. At n=m the tail is empty. -/
theorem dyadic_geometric_bank (hm : M.E m M.N) (cells : M.Cells I m L)
    (hk : M.E k M.N) (fw : M.IsFun W M.N (M.pow R))
    (cost : ∀ i U p, M.E i M.N → M.App W i U → M.AddTrace k i p →
      M.CostCover I R (M.succ p) U)
    (bank : M.DBank (h.space L M.two) R W m M.zero F) :
    M.DPrice k F (h.space L M.two) := by
  let H := h.space L M.two
  let P := fun n => ∀ p, M.AddTrace k n p → ∀ C, M.DBank H R W m n C → M.DPrice p C H
  have last : P m := fun _ _ _ e => h.dyadic_budget_end e
  have step : ∀ i, M.E i m → P (M.succ i) → P i := by
    intro i im tail p sum C c
    have hi := (h.nat_props hm).1 _ im
    obtain ⟨U,_,iu,_⟩ := fw.2 _ hi
    obtain ⟨X,hx⟩ := h.inside_exists H R U
    obtain ⟨Y,hy⟩ := h.dbank_exists H R W m (M.succ i)
    have cover := h.dyadic_budget_split fw c hx iu hy
    have a := (cost i U p hi iu sum).2
    have priceX := h.dprice_iff.mpr (h.cheap_iff.mp a _ hm _ cells _ hx)
    have priceY := tail _ ((h.add_peano hk).2 _ _ hi sum) Y hy
    exact h.dyadic_halves (h.df_space (h.df_cells hm cells)) cover priceX priceY
  exact h.dyadic_back hm P (dyadic_budget_syntax (M := M) k H R W m) last step
    k (h.add_peano hk).1 F bank

end IU872.ZF.Ops.Model
