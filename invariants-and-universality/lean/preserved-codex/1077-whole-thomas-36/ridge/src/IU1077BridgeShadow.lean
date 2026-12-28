import IU1077LiftDistance
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G D : Type} [Group G] [Group D] {W : Alphabet G} {V : Alphabet D}
  {f : G →* D} {w : G} {C δ : ℕ}

variable (pr : W.Projects V f) (hh : W.FourPoint δ) (line : W.LinearAxis w C)
  {M : ℕ} (diam : ∀ a x y : G, x ∈ track w a → y ∈ track w a → V.d (f x) (f y) ≤ M)

def shade (W : Alphabet G) (w : G) (C δ M : ℕ) := 7*W.span w C δ + 8*δ + M

include pr hh line diam in
theorem shadow {x y p : G} {k : ℕ} (h : W.Bridge w C δ x y)
    (b : W.Bend p x y k) (hk : k ≤ 8*δ) :
    V.d (f x) (f p) ≤ W.shade w C δ M ∧ V.d (f y) (f p) ≤ W.shade w C δ M := by
  obtain ⟨a,hx,hy⟩ := h
  have l := W.bend_foot hh line hx hy b
  let r := W.foot w a p
  have t := project_le pr p r
  rw [V.d_symm] at t
  have s (z : G) (hz : W.CloseTo w C δ a z) : V.d (f z) (f p) ≤ W.shade w C δ M := by
    obtain ⟨u,hu,lu⟩ := hz
    have j := project_le pr z u
    have k := diam a u r hu (W.foot_on ..).1
    have n := V.d_triangle (f z) (f u) (f r)
    have m := V.d_triangle (f z) (f r) (f p)
    change W.d p r ≤ _ at l
    unfold shade
    omega
  exact ⟨s x hx,s y hy⟩

/-- This segment realizes its length in the quotient and its
distance excess about the marked point exceeds the stated bound. -/
structure Remote (W : Alphabet G) (V : Alphabet D) (f : G →* D) (p : G)
    (K : ℕ) (x y : G) : Prop where
  opt : W.d x y = V.d (f x) (f y)
  far : ¬ V.Bend (f p) (f x) (f y) (2*K)

variable {x y p z : G} {K : ℕ} (r : W.Remote V f p K x y)

include pr r in
theorem remote_cut (t : W.d x z + W.d z y = W.d x y) :
    W.Remote V f p K x z ∧ W.Remote V f p K z y := by
  obtain ⟨u,v,k⟩ := split_lift pr r.opt t
  exact ⟨⟨u,fun b => r.far (V.extend_bend k (.inl b))⟩,⟨v,fun b => r.far (V.extend_bend k (.inr b))⟩⟩

include r in
theorem remote_shift {s : G} (hs : s ∈ f.ker) : W.Remote V f p K (s*x) (s*y) := by
  constructor
  · rw [W.d_left,map_mul,map_mul,MonoidHom.mem_ker.mp hs,one_mul,one_mul,← r.opt]
  rw [map_mul,map_mul,MonoidHom.mem_ker.mp hs,one_mul,one_mul]
  exact r.far

include pr r in
theorem remote_bend {k : ℕ} (b : W.Bend p x y k) (hk : k ≤ 2*K) : False := by
  apply r.far
  have := project_le pr x p
  have := project_le pr y p
  have := r.opt
  unfold Bend at *
  omega

end
end IU1077.Alphabet
