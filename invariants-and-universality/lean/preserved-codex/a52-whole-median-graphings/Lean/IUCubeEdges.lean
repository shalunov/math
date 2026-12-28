import IUGraphing
import IUWallRank
/-!
Dimension can be read purely as a bound on the dimensions of cube
subgraphs. Even the square faces at the origin detect the necessary
crossing family. This avoids requiring a specified labeling of the
walls, an isometry proof for a supplied subgraph, or a fixed degree.
-/
noncomputable section
open scoped Classical
open SimpleGraph GH Finset MedianCore
namespace IUMedian
universe u
variable {X : Type u} {G : SimpleGraph X}

variable {C : G.ConnectedComponent} {D : ℕ}

/-- The vertices of the cube on F are indexed by subsets of F.
Only injectivity and preservation of edges are required. -/
structure CubeEdges {I : Type*} (F : Finset I) (f : Finset I → V C) : Prop where
  inj : ∀ A ⊆ F, ∀ B ⊆ F, f A = f B → A = B
  step : ∀ A ⊆ F, ∀ i ∈ F, i ∉ A → G.Adj (f A).val (f (insert i A)).val

def GraphCubeBound (G : SimpleGraph X) (D : ℕ) : Prop :=
  ∀ (C : G.ConnectedComponent) (I : Type u) (F : Finset I) (f : Finset I → V C),
    CubeEdges F f → F.card ≤ D

theorem GraphCubeBound.metric (h : GraphCubeBound G D) : CubeBound G D := by
  intro C I F f iso
  apply h C I F f
  constructor
  · intro A ha B hb t
    have eq := iso A ha B hb
    rw [t,zeroD,eq_comm,Nat.add_eq_zero_iff,card_eq_zero,card_eq_zero] at eq
    exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp eq.1) (sdiff_eq_empty_iff_subset.mp eq.2)
  · intro A ha i hi hn
    apply dist_eq_one_iff_adj.mp
    have hA : insert i A ⊆ F := insert_subset hi ha
    have one : insert i A \ A = {i} := by
      ext j
      by_cases t : j = i <;> simp [t,hn]
    have none : A \ insert i A = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_insert _ _)
    exact (iso A ha _ hA).trans (by simp [one,none])

theorem diagonal (M : Median G) {x y z : V C}
    (a : d x y = 1) (b : d y z = 1) (h : x ≠ z) : d x z = 2 := by
  have u : d x z ≠ 0 := mt d_zero.mp h
  have i := sym z y
  have j := sym z x
  have k := sym y x
  rcases edge_split M a z with t|t <;> unfold Bt at t <;> omega

theorem square_cross (M : Median G) {x y z w : V C}
    (a : d x y = 1) (b : d x z = 1) (c : d y w = 1) (e : d z w = 1)
    (u : y ≠ z) (v : x ≠ w) : Cross (front x y) (front x z) := by
  have i := diagonal M ((sym y x).trans a) b u
  have j := diagonal M a c v
  have h₁ : x ∈ front x y := show d x x < d x y by simp [a]
  have h₂ : x ∈ front x z := show d x x < d x z by simp [b]
  have h₃ : z ∈ front x y := show d z x < d z y by rw [sym z x,sym z y,b,i]; decide
  have h₄ : z ∉ front x z := show ¬ d z x < d z z by simp
  have h₅ : y ∉ front x y := show ¬ d y x < d y y by simp
  have h₆ : y ∈ front x z := show d y x < d y z by rw [sym y x,a,i]; decide
  have h₇ : w ∉ front x y := show ¬ d w x < d w y by rw [sym w x,sym w y,c,j]; decide
  have h₈ : w ∉ front x z := show ¬ d w x < d w z by rw [sym w x,sym w z,e,j]; decide
  exact ⟨⟨x,h₁,h₂⟩,⟨z,h₃,h₄⟩,⟨y,h₅,h₆⟩,⟨w,h₇,h₈⟩⟩

variable {I : Type*} {F : Finset I} {f : Finset I → V C}

theorem CubeEdges.first (h : CubeEdges F f) (i : ↥F) : d (f ∅) (f {i.val}) = 1 :=
  dist_eq_one_iff_adj.mpr (h.step ∅ (empty_subset F) _ i.property (notMem_empty _))

theorem CubeEdges.upper (h : CubeEdges F f) (M : Median G) (hD : CubeBound G D) :
    F.card ≤ D := by
  let sides (i : ↥F) : H C := ⟨front (f ∅) (f {i.val}),left_side M (h.first i)⟩
  have cr (i j : ↥F) (hn : i ≠ j) : Cross (sides i).val (sides j).val := by
    have ne : i.val ≠ j.val := fun e => hn (Subtype.ext e)
    have hi : {i.val} ⊆ F := singleton_subset_iff.mpr i.property
    have hj : {j.val} ⊆ F := singleton_subset_iff.mpr j.property
    apply square_cross M (w:=f {i.val,j.val}) (h.first i) (h.first j)
    · rw [show ({i.val,j.val} : Finset I) = {j.val,i.val} by ext; simp [or_comm]]
      exact dist_eq_one_iff_adj.mpr (h.step _ hi _ j.property (by simp [ne.symm]))
    · exact dist_eq_one_iff_adj.mpr (h.step _ hj _ i.property (by simp [ne]))
    · exact fun e => ne (singleton_inj.mp (h.inj _ hi _ hj e))
    · intro e
      have eq := h.inj ∅ (empty_subset F) _ (insert_subset i.property hj) e
      exact notMem_empty i.val (eq.symm ▸ mem_insert_self _ _)
  have inj : Function.Injective sides := by
    intro i j e
    by_contra k
    obtain ⟨z,hz,t⟩ := (cr i j k).2.1
    exact t (e ▸ hz)
  have ub : (F.attach.image sides).card ≤ D := by
    apply crossbound M hD
    intro a ha b hb t
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact cr i j (fun e => t (congrArg sides e))
  rwa [card_image_of_injective _ inj,card_attach] at ub

theorem cube_iff (M : Median G) : GraphCubeBound G D ↔ CubeBound G D :=
  ⟨GraphCubeBound.metric,fun h _ _ _ _ c => c.upper M h⟩

theorem cube_of_degree (bd : DegreeBound G) : ∃ D, GraphCubeBound G D := by
  obtain ⟨N,q⟩ := bd
  refine ⟨N,?_⟩
  intro C I F f h
  let u (i : ↥F) := (f {i.val}).val
  obtain ⟨s,hs,c⟩ := q (f ∅).val
  have sub : F.attach.image u ⊆ s := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact hs _ (dist_eq_one_iff_adj.mp (h.first i))
  have inj : Function.Injective u := by
    intro i j e
    exact Subtype.ext (singleton_inj.mp (h.inj _ (singleton_subset_iff.mpr i.property)
      _ (singleton_subset_iff.mpr j.property) (Subtype.ext e)))
  have upper := (card_le_card sub).trans c
  rwa [card_image_of_injective _ inj,card_attach] at upper

end IUMedian
