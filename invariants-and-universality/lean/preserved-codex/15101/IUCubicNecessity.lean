import IUCubicGraph
import IUCubicCyclic

/-! # The cubic test, necessity for arbitrary extensions -/

noncomputable section
universe u v w r

namespace IUCubic
variable {K : Type u} [Field K] {V W Z L : Type v}
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z] [LieRing L] [LieAlgebra K L]
  {H : Type w} [LieRing H] [LieAlgebra K H] {I E : Type r}

namespace Split
variable (D : Split K L V W Z)

def liftV : V →ₗ[K] L := D.e.symm.toLinearMap.comp (LinearMap.inl K _ _)

def liftW : W →ₗ[K] L :=
  D.e.symm.toLinearMap.comp ((LinearMap.inr K _ _).comp (LinearMap.inl K _ _))

def liftZ : Z →ₗ[K] L :=
  D.e.symm.toLinearMap.comp ((LinearMap.inr K _ _).comp (LinearMap.inr K _ _))

lemma coordV (x : V) : D.e (D.liftV x) = (x, 0, 0) := D.e.apply_symm_apply _
lemma coordW (w : W) : D.e (D.liftW w) = (0, w, 0) := D.e.apply_symm_apply _
lemma coordZ (z : Z) : D.e (D.liftZ z) = (0, 0, z) := D.e.apply_symm_apply _

lemma vv (x y : V) :
    ⁅D.liftV x, D.liftV y⁆ = D.liftW (D.β x y) + D.liftZ (D.F x y) := by
  apply D.e.injective
  rw [D.br, D.coordV, D.coordV, map_add, D.coordW, D.coordZ]
  simp

lemma triple (x y t : V) :
    ⁅⁅D.liftV x, D.liftV y⁆, D.liftV t⁆ = D.liftZ (D.τ (D.β x y) t) := by
  apply D.e.injective
  rw [D.br, D.br, D.coordV, D.coordV, D.coordV, D.coordZ]
  simp

/-- The extension is defined on all of H even when H is infinite dimensional. -/
theorem extend (f : L →ₗ⁅K⁆ H) (hf : Function.Injective f) (χ : Module.Dual K Z) :
    ∃ ψ : Module.Dual K H, ∀ z, ψ (f (D.liftZ z)) = χ z := by
  let g := f.toLinearMap.comp D.liftZ
  have hg : Function.Injective g := by
    intro z t h
    have h' := congrArg D.e (hf h)
    rw [D.coordZ, D.coordZ] at h'
    exact congrArg (fun p => p.2.2) h'
  obtain ⟨p, hp⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  refine ⟨χ.comp p, fun z => congrArg χ ?_⟩
  exact LinearMap.congr_fun hp z

theorem vanish_top (span_τ : Submodule.span K (Set.range fun p : W × V => D.τ p.1 p.2) = ⊤)
    (q : Module.Dual K L) (hq : ∀ x y t : L, q ⁅⁅x,y⁆,t⁆ = 0) (z : Z) :
    q (D.liftZ z) = 0 := by
  let p := q.comp D.liftZ
  have hp : p = 0 := by
    apply LinearMap.ext_on span_τ
    rintro _ ⟨⟨w,t⟩,rfl⟩
    have hw : p.comp (D.τ.flip t) = 0 := by
      apply LinearMap.ext_on D.span_β
      rintro _ ⟨⟨x,y⟩,rfl⟩
      change q (D.liftZ (D.τ (D.β x y) t)) = 0
      rw [← D.triple, hq]
    exact LinearMap.congr_fun hw w
  exact LinearMap.congr_fun hp z

end Split

namespace GraphExtension
variable (G : GraphExtension K H I E)

/-- Choose simultaneous lifts of the individual vertex vectors. -/
theorem vertices [DecidableEq I] :
    ∃ b : I → H, ∀ i j, G.vertex j (b i) = if j = i then 1 else 0 := by
  have h (i : I) : ∃ x : H, ∀ j, G.vertex j x = if j = i then 1 else 0 := by
    have ha : (Function.support fun j => if j = i then (1 : K) else 0).Finite := by
      apply (Set.finite_singleton i).subset
      intro j hj
      by_contra hn
      exact hj (by simp [show j ≠ i from hn])
    obtain ⟨x,hx,_⟩ := G.onto _ (fun _ => 0) ha (by simp)
    exact ⟨x,hx⟩
  exact Classical.axiomOfChoice h

/-- Restrict the generator coordinates on the image to the union of their supports
on a finite basis. The graph itself need not be finite. -/
theorem restrict [FiniteDimensional K V] (f : V →ₗ[K] H) :
    ∃ s : Finset I, ∀ i ∉ s, ∀ x : V, G.vertex i (f x) = 0 := by
  let b := Module.finBasis K V
  have hs := Set.finite_iUnion fun j => G.vertex_finite (f (b j))
  refine ⟨hs.toFinset, ?_⟩
  intro i hi x
  have h : (G.vertex i).comp f = 0 := by
    apply b.ext
    intro j
    by_contra hn
    exact hi (hs.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨j,hn⟩))
  exact LinearMap.congr_fun h x

/-- Triple brackets depend only on the generator coordinates. -/
lemma triple_congr {x x' y y' t t' : H}
    (hx : ∀ i, G.vertex i x = G.vertex i x')
    (hy : ∀ i, G.vertex i y = G.vertex i y')
    (ht : ∀ i, G.vertex i t = G.vertex i t') :
    ⁅⁅x,y⁆,t⁆ = ⁅⁅x',y'⁆,t'⁆ := by
  have h₁ : ⁅⁅x,y⁆,t⁆ = ⁅⁅x',y'⁆,t⁆ := by
    apply sub_eq_zero.mp
    rw [← sub_lie]
    exact G.central _ (by intro i; simp [G.vertex_lie])
      (by intro e; simp [G.edge_lie, hx, hy]) _
  have h₂ (a c : H) : ⁅c, ⁅a,t⁆⁆ = ⁅c, ⁅a,t'⁆⁆ := by
    apply sub_eq_zero.mp
    rw [← lie_sub, ← lie_skew]
    rw [G.central _ (by intro i; simp [G.vertex_lie])
      (by intro e; simp [G.edge_lie, ht]), neg_zero]
  rw [h₁, lie_lie, lie_lie, h₂, h₂]

lemma actual_pair [DecidableEq I] (b : I → H)
    (hb : ∀ i j, G.vertex j (b i) = if j = i then 1 else 0)
    (ψ : Module.Dual K H) (i j k : I) (h : ψ ⁅⁅b i,b j⁆,b k⁆ ≠ 0) :
    ∃ e, (G.s e = i ∧ G.d e = j) ∨ (G.s e = j ∧ G.d e = i) := by
  by_contra hn
  apply h
  have he (e : E) : G.edge e ⁅b i,b j⁆ = 0 := by
    rw [G.edge_lie, hb, hb, hb, hb]
    have h₁ : G.s e = i → G.d e ≠ j := fun a c => hn ⟨e, Or.inl ⟨a,c⟩⟩
    have h₂ : G.s e = j → G.d e ≠ i := fun a c => hn ⟨e, Or.inr ⟨a,c⟩⟩
    have mul0 (l m : I) (hm : G.s e = l → G.d e ≠ m) :
        (if G.s e = l then (1 : K) else 0) * (if G.d e = m then 1 else 0) = 0 := by
      by_cases hl : G.s e = l
      · simp [hm hl]
      · simp [hl]
    rw [mul0 i j h₁, mul0 j i h₂, sub_zero]
  rw [G.central _ (fun l => G.vertex_lie l _ _) he, map_zero]

lemma pull_edge (D : Split K L V W Z)
    (span_τ : Submodule.span K (Set.range fun p : W × V => D.τ p.1 p.2) = ⊤)
    (f : L →ₗ⁅K⁆ H) (e : E) :
    wedge ((G.vertex (G.s e)).comp (f.toLinearMap.comp D.liftV))
      ((G.vertex (G.d e)).comp (f.toLinearMap.comp D.liftV)) ∈ U D.β := by
  let q := (G.edge e).comp f.toLinearMap
  have hq (x y t : L) : q ⁅⁅x,y⁆,t⁆ = 0 := by
    change G.edge e (f ⁅⁅x,y⁆,t⁆) = 0
    rw [LieHom.map_lie, LieHom.map_lie, G.edge_lie, G.vertex_lie, G.vertex_lie]
    ring
  refine ⟨q.comp D.liftW, ?_⟩
  funext x y
  change q (D.liftW (D.β x y)) = _
  rw [← add_zero (q _), ← D.vanish_top span_τ q hq (D.F x y), ← map_add, ← D.vv]
  change G.edge e (f ⁅D.liftV x, D.liftV y⁆) = _
  rw [LieHom.map_lie, G.edge_lie]
  rfl

end GraphExtension

lemma wedge_swap {β : V →ₗ[K] V →ₗ[K] W} {a b : Module.Dual K V}
    (h : wedge a b ∈ U β) : wedge b a ∈ U β := by
  obtain ⟨ℓ,hℓ⟩ := h
  refine ⟨-ℓ, ?_⟩
  funext x y
  change -ℓ (β x y) = _
  have H : ℓ (β x y) = wedge a b x y := congrFun (congrFun hℓ x) y
  rw [H]
  unfold wedge
  ring

lemma triple_jacobi (x y t : H) :
    ⁅⁅x,y⁆,t⁆ + ⁅⁅y,t⁆,x⁆ + ⁅⁅t,x⁆,y⁆ = 0 := by
  rw [← lie_skew ⁅x,y⁆ t, ← lie_skew ⁅y,t⁆ x, ← lie_skew ⁅t,x⁆ y,
    ← neg_add, ← neg_add, lie_jacobi t x y, neg_zero]

/-- No finiteness hypothesis on H, I or E. The finite sampling set comes
from V alone, and the functional ψ is extended from the embedded Z. -/
theorem necessary [FiniteDimensional K V] (D : Split K L V W Z)
    (span_τ : Submodule.span K (Set.range fun p : W × V => D.τ p.1 p.2) = ⊤)
    (G : GraphExtension K H I E) (f : L →ₗ⁅K⁆ H) (hf : Function.Injective f) :
    ∀ χ, T D.β D.τ χ ∈ J (U D.β) := by
  classical
  intro χ
  obtain ⟨ψ,hψ⟩ := D.extend f hf χ
  obtain ⟨b,hb⟩ := G.vertices
  let g := f.toLinearMap.comp D.liftV
  obtain ⟨s,hs⟩ := G.restrict g
  let a : I → Module.Dual K V := fun i => (G.vertex i).comp g
  let c := fun i j k => ψ ⁅⁅b i,b j⁆,b k⁆
  have pair (i j k : I) (h : c i j k ≠ 0) : wedge (a i) (a j) ∈ U D.β := by
    obtain ⟨e, (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ := G.actual_pair b hb ψ i j k h
    · exact G.pull_edge D span_τ f e
    · exact wedge_swap (G.pull_edge D span_τ f e)
  have diag (i k : I) : c i i k = 0 := by simp [c]
  have skew (i j k : I) : c j i k = -c i j k := by
    unfold c
    rw [← lie_skew (b j) (b i), neg_lie, map_neg]
  have jac (i j k : I) : c i j k + c j k i + c k i j = 0 := by
    unfold c
    rw [← map_add, ← map_add, triple_jacobi, map_zero]
  let p := fun x : V => ∑ i ∈ s, a i x • b i
  have hp (x : V) (j : I) : G.vertex j (g x) = G.vertex j (p x) := by
    simp only [p, map_sum, map_smul, hb, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq]
    by_cases hj : j ∈ s
    · simp [hj, a]
    · simp [hj, hs j hj]
  have eq : T D.β D.τ χ = fun x y t =>
      ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, a i x * a j y * a k t * c i j k := by
    funext x y t
    unfold T
    rw [← hψ, ← D.triple, LieHom.map_lie, LieHom.map_lie]
    change ψ ⁅⁅g x, g y⁆, g t⁆ = _
    rw [G.triple_congr (hp x) (hp y) (hp t)]
    simp only [p, lie_sum, sum_lie]
    simp only [lie_smul, smul_lie, map_sum, map_smul,
      smul_eq_mul, c, mul_assoc, mul_comm, mul_left_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [eq]
  exact cyclic_mem _ _ _ _ diag skew jac pair

end IUCubic
