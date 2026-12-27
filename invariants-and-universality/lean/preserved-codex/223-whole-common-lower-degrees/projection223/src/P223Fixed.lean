import P223Descent
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Project
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}

/-- The unary set map of actual singleton outputs, including on the exceptional set. -/
def graphOne (M : Model.{u}) (Y : M.obj) :=
  array M (degreeSpace M) (fun d => single M (read M Y d))

theorem graphOne_at (Y : M.obj) (z : Real M) :
    read M (graphOne M Y) (degree z) = single M (read M Y (degree z)) :=
  array_read (array_spec (f:=fun d => single M (read M Y d)) (by unfold single; cp223))
    (degree_bound z)

theorem graphOne_unary (f : isMap M Y) : unary M (graphOne M Y) := by
  intro z
  rw [graphOne_at]
  exact ⟨single_fin _ _,single_degree (f _)⟩

theorem graphOne_diffuse (h : DiffuseLaw Y x) : Diffuse (graphOne M Y) x := by
  intro d
  apply (h d).imp
  intro u e p
  rw [out,graphOne_at,single_mem] at p
  exact e p.symm

theorem charged_or_obstruction (ad : AD M) (f : isMap M Y) (h : DiffuseLaw Y x) :
    charged Y x (degree x) ∨ ObstructedOne M := by
  have unique : UniqueValues M (graphOne M Y) := by
    intro z d e hd he
    rw [graphOne_at,single_mem] at hd he
    exact hd.trans he.symm
  apply Or.imp_left _ (single_above ad (graphOne_unary f) unique x (graphOne_diffuse h))
  intro v
  apply (charged_iff ad _ _ _).mpr
  apply AE.imp v
  intro z k
  exact (lower_degree _ _).mpr (k _ (by rw [out,graphOne_at,single_mem]; rfl))

/-- Precise equivalence, without an input assumption about any finite-set slice. -/
theorem fixed_failure_iff (M : Model.{u}) (ad : AD M) :
    ObstructedOne M ↔
      ∃ (Y : M.obj) (x : Real M), isMap M Y ∧ DiffuseLaw Y x ∧ ¬charged Y x (degree x) := by
  constructor
  · rintro ⟨x,G,C,B,o⟩
    exact ⟨_,x,descent_map x G B,descent_diffuse o,decode_on_positive o⟩
  rintro ⟨Y,x,f,h,u⟩
  exact (charged_or_obstruction ad f h).resolve_left u

/-- Consume the original FiniteSlices directly at this one graph and base.
No Borel condition is imposed on the map. -/
theorem charged_of_slices (sl : FiniteSlices M) (f : isMap M Y) (h : DiffuseLaw Y x) :
    charged Y x (degree x) := by
  obtain ⟨K,_,_,k⟩ := sl _ (graphOne_unary f) x M.empty
  have e : ∀ d, ¬M.mem d K := by
    intro d v
    obtain ⟨_,_,t,b⟩ := witness (finite_countable (single_fin M M.empty))
      (typical_pair k (graphOne_diffuse h d))
    exact b (t.1 d v)
  apply (charge_cone _ _ _).mpr
  intro n
  obtain ⟨t,_,b,z⟩ := witness (finite_countable (single_fin M M.empty)) (typical_pair k n)
  have l := b.2 (value Y x (row M t M.empty)) (by rw [graphOne_at,single_mem]; rfl) (e _)
  obtain ⟨y,q,u⟩ := l
  exact z ⟨y,q,(join_l _ _).trans u⟩

theorem no_one_of_slices (sl : FiniteSlices M) : ¬ObstructedOne M := by
  rintro ⟨x,G,C,B,o⟩
  exact decode_on_positive o (charged_of_slices sl (descent_map x G B) (descent_diffuse o))

end IU223FO.Project
