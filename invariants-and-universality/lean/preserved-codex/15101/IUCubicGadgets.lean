import IUCubicCore

/-!
Finite graph gadgets for the cubic test.  A separate vertex type retains distinct
copies even when the labels are equal.  The map γ records the brackets of edges
with generators after pushing the central lines into Z.
-/

noncomputable section

namespace IUCubic

universe u v

variable {K : Type u} [Field K] {V W Z : Type v}
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

/-- The independent edge coordinates of the graph bracket. -/
def delta {I E : Type} (s d : E → I) (x y : I → K) (e : E) : K :=
  x (s e) * y (d e) - y (s e) * x (d e)

/-- A finite oriented simple graph, two maps into its vertex and edge spaces,
and a bilinear central bracket satisfying Jacobi on the *whole* vertex space. -/
structure Gadget (β : V →ₗ[K] V →ₗ[K] W) (Z : Type v) [AddCommGroup Z] [Module K Z] where
  I : Type
  E : Type
  finiteI : Fintype I
  finiteE : Fintype E
  s : E → I
  d : E → I
  loop : ∀ e, s e ≠ d e
  unique : ∀ e f, s e = s f → d e = d f → e = f
  oriented : ∀ e f, s e = d f → d e ≠ s f
  A : V →ₗ[K] (I → K)
  B : W →ₗ[K] (E → K)
  γ : (E → K) →ₗ[K] (I → K) →ₗ[K] Z
  compat : ∀ x y, B (β x y) = delta s d (A x) (A y)
  jacobi : ∀ x y t, γ (delta s d x y) t + γ (delta s d y t) x + γ (delta s d t x) y = 0

attribute [instance] Gadget.finiteI Gadget.finiteE

variable {β : V →ₗ[K] V →ₗ[K] W} {τ : W →ₗ[K] V →ₗ[K] Z}

namespace Gadget

/-- One central line pushed forward by the map taking its generator to z. -/
private def line {E I : Type} (e : E) (i : I) (z : Z) :
    (E → K) →ₗ[K] (I → K) →ₗ[K] Z :=
  (LinearMap.proj e).smulRight ((LinearMap.proj i).smulRight z)

private lemma line_apply {E I : Type} (e : E) (i : I) (z : Z) (w : E → K) (v : I → K) :
    line e i z w v = (w e * v i) • z :=
  (mul_smul (w e) (v i) z).symm

/-- Disjoint union of graphs, taking the sum of the two top coordinates in Z.
There are no mixed terms. -/
private def join (G H : Gadget β Z) : Gadget β Z where
  I := G.I ⊕ H.I
  E := G.E ⊕ H.E
  finiteI := inferInstance
  finiteE := inferInstance
  s := Sum.map G.s H.s
  d := Sum.map G.d H.d
  loop := by
    rintro (e|e)
    · exact fun h => G.loop e (Sum.inl.inj h)
    · exact fun h => H.loop e (Sum.inr.inj h)
  unique := by
    rintro (e|e) (f|f) hs hd
    · exact congrArg Sum.inl (G.unique e f (Sum.inl.inj hs) (Sum.inl.inj hd))
    · cases hs
    · cases hs
    · exact congrArg Sum.inr (H.unique e f (Sum.inr.inj hs) (Sum.inr.inj hd))
  oriented := by
    rintro (e|e) (f|f) hs hd
    · exact G.oriented e f (Sum.inl.inj hs) (Sum.inl.inj hd)
    · cases hs
    · cases hs
    · exact H.oriented e f (Sum.inr.inj hs) (Sum.inr.inj hd)
  A := LinearMap.pi (Sum.elim (fun i => (LinearMap.proj i).comp G.A)
    (fun i => (LinearMap.proj i).comp H.A))
  B := LinearMap.pi (Sum.elim (fun e => (LinearMap.proj e).comp G.B)
    (fun e => (LinearMap.proj e).comp H.B))
  γ := G.γ.compl₁₂ (LinearMap.funLeft K K Sum.inl) (LinearMap.funLeft K K Sum.inl) +
       H.γ.compl₁₂ (LinearMap.funLeft K K Sum.inr) (LinearMap.funLeft K K Sum.inr)
  compat := by
    intro x y
    funext e
    cases e with
    | inl e => exact congrFun (G.compat x y) e
    | inr e => exact congrFun (H.compat x y) e
  jacobi := by
    intro x y t
    have hj := congrArg₂ (· + ·) (G.jacobi (x ∘ Sum.inl) (y ∘ Sum.inl) (t ∘ Sum.inl))
      (H.jacobi (x ∘ Sum.inr) (y ∘ Sum.inr) (t ∘ Sum.inr))
    rw [add_zero] at hj
    simp only [LinearMap.add_apply]
    conv_lhs => lhs; rw [add_add_add_comm]
    rw [add_add_add_comm]
    exact hj

/-- Realisation on triples of generators. -/
private def Gives (β : V →ₗ[K] V →ₗ[K] W) (F : V → V → V → Z) : Prop :=
  ∃ G : Gadget β Z, ∀ x y t, G.γ (G.B (β x y)) (G.A t) = F x y t

private lemma gives_add {F H : V → V → V → Z} (hF : Gives β F) (hH : Gives β H) :
    Gives β (F + H) := by
  obtain ⟨G, hG⟩ := hF
  obtain ⟨D, hD⟩ := hH
  exact ⟨join G D, fun x y t => congrArg₂ (· + ·) (hG x y t) (hD x y t)⟩

private lemma gives_zero : Gives β (0 : V → V → V → Z) := by
  refine ⟨{
    I := Empty
    E := Empty
    finiteI := inferInstance
    finiteE := inferInstance
    s := Empty.elim
    d := Empty.elim
    loop := fun i => nomatch i
    unique := fun i => nomatch i
    oriented := fun i => nomatch i
    A := 0
    B := 0
    γ := 0
    compat := fun _ _ => funext fun i => nomatch i
    jacobi := by simp }, fun _ _ _ => rfl⟩

private def pair {P : Type*} (a b : P) (i : Bool) : P := bif i then b else a

private lemma zero_coeff {r : K} (z : Z) (h : r = 0) : r • z = 0 := by
  rw [h, zero_smul]

/-- A single edge, with its central bracket supported on either endpoint. -/
private lemma endpoint {a b : Module.Dual K V} (h : wedge a b ∈ U β) (p : Bool) (z : Z) :
    Gives β (fun x y t => term a b (pair a b p) x y t • z) := by
  obtain ⟨ℓ, hℓ⟩ := h
  let G : Gadget β Z := {
    I := Bool
    E := Unit
    finiteI := inferInstance
    finiteE := inferInstance
    s := fun _ => false
    d := fun _ => true
    loop := fun _ => Bool.false_ne_true
    unique := fun e f _ _ => Subsingleton.elim e f
    oriented := fun _ _ h => (Bool.false_ne_true h).elim
    A := LinearMap.pi (pair a b)
    B := LinearMap.pi fun _ => ℓ
    γ := line () p z
    compat := fun x y => funext fun _ => congrFun (congrFun hℓ x) y
    jacobi := by
      intro x y t
      simp only [line_apply, ← add_smul]
      apply zero_coeff
      cases p <;> unfold delta <;> ring }
  refine ⟨G, ?_⟩
  intro x y t
  change line () p z (fun _ => ℓ (β x y)) _ = _
  rw [line_apply]
  change (ℓ (β x y) * pair a b p t) • z = _
  rw [show ℓ (β x y) = wedge a b x y from congrFun (congrFun hℓ x) y]
  rfl

/-- A path of length two. Its two edges supply opposite signs at the two
cyclic positions. The scalar polynomial identity is valid in every field. -/
private lemma difference {a b c : Module.Dual K V} (h : wedge a b ∈ U β)
    (g : wedge b c ∈ U β) (z : Z) :
    Gives β (fun x y t => (term a b c - term b c a) x y t • z) := by
  obtain ⟨ℓ, hℓ⟩ := h
  obtain ⟨m, hm⟩ := g
  let G : Gadget β Z := {
    I := Option Bool
    E := Bool
    finiteI := inferInstance
    finiteE := inferInstance
    s := pair none (some false)
    d := some
    loop := by decide
    unique := by decide
    oriented := by decide
    A := LinearMap.pi (fun i => Option.elim i a (pair b c))
    B := LinearMap.pi (pair ℓ m)
    γ := line false (some true) z - line true none z
    compat := by
      intro x y
      funext e
      cases e
      · exact congrFun (congrFun hℓ x) y
      · exact congrFun (congrFun hm x) y
    jacobi := by
      intro x y t
      simp only [LinearMap.sub_apply, line_apply, ← sub_smul, ← add_smul]
      apply zero_coeff
      simp only [delta, pair, Bool.cond_false, Bool.cond_true]
      ring }
  refine ⟨G, ?_⟩
  intro x y t
  change line false (some true) z (G.B (β x y)) (G.A t) -
    line true none z (G.B (β x y)) (G.A t) = _
  simp only [line_apply, ← sub_smul]
  change (ℓ (β x y) * c t - m (β x y) * a t) • z = _
  rw [show ℓ (β x y) = wedge a b x y from congrFun (congrFun hℓ x) y,
      show m (β x y) = wedge b c x y from congrFun (congrFun hm x) y]
  rfl

/-- Any scalar tensor in the prescribed span can be realised with an arbitrary
vector coefficient. Scaling acts on the central line, leaving the graph intact. -/
private lemma weighted {f : V → V → V → K} (h : f ∈ J (U β)) (z : Z) :
    Gives β (fun x y t => f x y t • z) := by
  unfold J at h
  induction h using Submodule.span_induction generalizing z with
  | mem f hf =>
    change Gen (U β) f at hf
    cases hf with
    | left g => exact endpoint g false z
    | right g => exact endpoint g true z
    | diff g h => exact difference g h z
  | zero =>
    simp only [Pi.zero_apply, zero_smul]
    exact gives_zero
  | add f g _ _ ihf ihg =>
    simp only [Pi.add_apply, add_smul]
    exact gives_add (ihf z) (ihg z)
  | smul r f _ ih =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_comm r]
    exact ih (r • z)

private lemma gives_sum {ι : Type*} (s : Finset ι) (F : ι → V → V → V → Z)
    (hF : ∀ i, Gives β (F i)) : Gives β (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact gives_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact gives_add (hF i) ih

/-- Expand the full vector-valued triple bracket using a basis of Z and the
corresponding dual coordinates. This works also when Z is zero. -/
private lemma vector_triple [FiniteDimensional K Z] (test : ∀ χ, T β τ χ ∈ J (U β)) :
    Gives β (fun x y t => τ (β x y) t) := by
  let b := Module.finBasis K Z
  let F := fun i x y t => T β τ (b.coord i) x y t • b i
  have hsum : (∑ i, F i) = fun x y t => τ (β x y) t := by
    funext x y t
    simp only [Finset.sum_apply]
    exact b.sum_repr (τ (β x y) t)
  rw [← hsum]
  exact gives_sum Finset.univ F (fun i => weighted (test (b.coord i)) (b i))

end Gadget

/-- Sufficiency at the level of the two induced brackets. Only the *actual*
edge pairs of a finite disjoint union of single edges and length-two paths
are used. The triple identity extends to the middle layer by spanning. -/
theorem exists_gadget [FiniteDimensional K Z]
    (span_β : Submodule.span K (Set.range fun p : V × V => β p.1 p.2) = ⊤)
    (test : ∀ χ, T β τ χ ∈ J (U β)) :
    ∃ G : Gadget β Z, ∀ w v, G.γ (G.B w) (G.A v) = τ w v := by
  obtain ⟨G, hG⟩ := Gadget.vector_triple test
  refine ⟨G, ?_⟩
  intro w v
  have hw : w ∈ Submodule.span K (Set.range fun p : V × V => β p.1 p.2) := by
    rw [span_β]
    exact Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨⟨x, y⟩, rfl⟩ := h
    exact hG x y v
  | zero => simp
  | add w w' _ _ ih ih' => simp [ih, ih']
  | smul r w _ ih => simp [ih]

end IUCubic
