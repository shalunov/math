import IUCubicGraph
import IUCubicGadgets

/-!
# A finite-dimensional host for the cubic test

We write the central pushout in coordinates.  The disjoint graph contributes
its vertex and edge spaces.  The extra summand contributes V and W.  There
is a *single* copy of Z, receiving the maps from the top lines and the central
correction of the full bracket on V.  The graph quotient forgets W and Z.
-/

noncomputable section

namespace IUCubic

universe u v w r

variable {K : Type u} [Field K] {L V W Z : Type v} [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

namespace Host

section

variable {I E : Type} (s d : E → I)

private lemma delta_add_left (x y t : I → K) :
    delta s d (x + y) t = delta s d x t + delta s d y t := by
  funext e
  simp only [delta, Pi.add_apply]
  ring

private lemma delta_add_right (x y t : I → K) :
    delta s d x (y + t) = delta s d x y + delta s d x t := by
  funext e
  simp only [delta, Pi.add_apply]
  ring

private lemma delta_smul (a : K) (x y : I → K) :
    delta s d x (a • y) = a • delta s d x y := by
  funext e
  simp only [delta, Pi.smul_apply, smul_eq_mul]
  ring

private lemma delta_neg (x y : I → K) :
    delta s d x y = -delta s d y x := by
  funext e
  simp [delta]

private lemma delta_self (x : I → K) : delta s d x x = 0 := by
  funext e
  simp [delta]

private lemma delta_zero_left (x : I → K) : delta s d 0 x = 0 := by
  funext e
  simp [delta]

private lemma delta_zero_right (x : I → K) : delta s d x 0 = 0 := by
  funext e
  simp [delta]

end

variable (D : Split K L V W Z) (G : Gadget D.β Z)

private lemma alternating (v : V) : D.β v v = 0 ∧ D.F v v = 0 := by
  have h := D.br (D.e.symm (v, 0, 0)) (D.e.symm (v, 0, 0))
  constructor
  · simpa using (congrArg (fun p => p.2.1) h).symm
  · simpa using (congrArg (fun p => p.2.2) h).symm

/-- Vertex, edge, extra vertex, extra middle and shared central coordinates. -/
private abbrev Block {β : V →ₗ[K] V →ₗ[K] W} (G : Gadget β Z) :=
  (G.I → K) × (G.E → K) × V × W × Z

private def br (x y : Block G) : Block G :=
  (0, delta G.s G.d x.1 y.1, 0, D.β x.2.2.1 y.2.2.1,
    D.F x.2.2.1 y.2.2.1 + G.γ x.2.1 y.1 - G.γ y.2.1 x.1)

private lemma br_add_left (x y t : Block G) :
    br D G (x + y) t = br D G x t + br D G y t := by
  simp [br, delta_add_left]
  abel

private lemma br_add_right (x y t : Block G) :
    br D G x (y + t) = br D G x y + br D G x t := by
  simp [br, delta_add_right]
  abel

private lemma br_smul (a : K) (x y : Block G) :
    br D G x (a • y) = a • br D G x y := by
  simp [br, delta_smul, smul_add, smul_sub]

private lemma br_self (x : Block G) : br D G x x = 0 := by
  obtain ⟨hb, hf⟩ := alternating D x.2.2.1
  simp [br, delta_self, hb, hf]

private lemma br_jacobi (x y t : Block G) :
    br D G x (br D G y t) = br D G (br D G x y) t + br D G y (br D G x t) := by
  have h := G.jacobi x.1 y.1 t.1
  simp [br, delta_zero_left, delta_zero_right, delta_neg G.s G.d x.1 t.1]
  rw [add_right_comm] at h
  exact (eq_neg_of_add_eq_zero_left h).symm

/-- ULift only changes the ambient universe, never the dimension. -/
@[instance_reducible]
private def hostRing : LieRing (ULift.{w} (Block G)) where
  toAddCommGroup := inferInstance
  bracket x y := ⟨br D G x.down y.down⟩
  add_lie x y t := ULift.ext (br_add_left D G x.down y.down t.down)
  lie_add x y t := ULift.ext (br_add_right D G x.down y.down t.down)
  lie_self x := ULift.ext (br_self D G x.down)
  leibniz_lie x y t := ULift.ext (br_jacobi D G x.down y.down t.down)

/-- Extra copies of V and W separate the first two layers, even if some or all
of the graph labels vanish. The copy of Z is kept unchanged. -/
private def send : L →ₗ[K] Block G where
  toFun x := (G.A (D.e x).1, G.B (D.e x).2.1, D.e x)
  map_add' x y := by simp
  map_smul' a x := by simp

private lemma send_injective : Function.Injective (send D G) := by
  intro x y h
  exact D.e.injective (congrArg (fun p => p.2.2) h)

private lemma send_lie (hG : ∀ w v, G.γ (G.B w) (G.A v) = D.τ w v) (x y : L) :
    send D G ⁅x, y⁆ = br D G (send D G x) (send D G y) := by
  change (G.A (D.e ⁅x,y⁆).1, G.B (D.e ⁅x,y⁆).2.1, D.e ⁅x,y⁆) =
    br D G (G.A (D.e x).1, G.B (D.e x).2.1, D.e x) (G.A (D.e y).1, G.B (D.e y).2.1, D.e y)
  rw [D.br]
  simp only [br, map_zero, G.compat, hG]

variable [FiniteDimensional K V]

/-- The quotient graph adds one isolated vertex for each basis vector of V. -/
private abbrev Vertices {β : V →ₗ[K] V →ₗ[K] W} (G : Gadget β Z) :=
  G.I ⊕ Fin (Module.finrank K V)

private def vertex : Vertices G → Module.Dual K (Block G)
  | .inl i => {
      toFun := fun x => x.1 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | .inr j => {
      toFun := fun x => (Module.finBasis K V).equivFun x.2.2.1 j
      map_add' := by intros; simp
      map_smul' := by intros; simp }

private def edge (e : G.E) : Module.Dual K (Block G) where
  toFun x := x.2.1 e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma onto (a : Vertices G → K) (b : G.E → K) :
    ∃ x : Block G, (∀ i, vertex D G i x = a i) ∧ (∀ e, edge D G e x = b e) := by
  let q := (Module.finBasis K V).equivFun
  refine ⟨(a ∘ Sum.inl, b, q.symm (a ∘ Sum.inr), 0, 0), ?_, fun _ => rfl⟩
  rintro (i|j)
  · rfl
  · exact congrFun (q.apply_symm_apply (a ∘ Sum.inr)) j

private lemma vertex_br (i : Vertices G) (x y : Block G) : vertex D G i (br D G x y) = 0 := by
  cases i with
  | inl i => rfl
  | inr j => exact congrFun ((Module.finBasis K V).equivFun.map_zero) j

private lemma central (x : Block G) (hv : ∀ i, vertex D G i x = 0)
    (he : ∀ e, edge D G e x = 0) (y : Block G) : br D G x y = 0 := by
  have ha : x.1 = 0 := funext fun i => hv (.inl i)
  have hb : x.2.1 = 0 := funext he
  have hc : x.2.2.1 = 0 := by
    apply (Module.finBasis K V).equivFun.injective
    rw [map_zero]
    exact funext fun j => hv (.inr j)
  simp [br, ha, hb, hc, delta_zero_left]

private theorem assemble [FiniteDimensional K W] [FiniteDimensional K Z]
    (hG : ∀ w v, G.γ (G.B w) (G.A v) = D.τ w v) : Embeds.{u,v,w,r} K L true := by
  let H := ULift.{w} (Block G)
  let hr : LieRing H := hostRing D G
  let ha : LieAlgebra K H := {
    toModule := inferInstance
    lie_smul := fun a x y => ULift.ext (br_smul D G a x.down y.down) }
  let down : H ≃ₗ[K] Block G := ULift.moduleEquiv
  let f : L →ₗ⁅K⁆ H := {
    toLinearMap := down.symm.toLinearMap.comp (send D G)
    map_lie' := fun {x y} => ULift.ext (send_lie D G hG x y) }
  refine ⟨H, hr, ha, ULift.{r} (Vertices G), ULift.{r} G.E, ?_,
    fun _ => down.symm.finiteDimensional, f, down.symm.injective.comp (send_injective D G)⟩
  refine ⟨{
    s := fun e => ⟨.inl (G.s e.down)⟩
    d := fun e => ⟨.inl (G.d e.down)⟩
    loop := fun e h => G.loop e.down (Sum.inl.inj (ULift.up_inj.mp h))
    unique := fun e f hs hd =>
      ULift.ext (G.unique e.down f.down (Sum.inl.inj (ULift.up_inj.mp hs))
        (Sum.inl.inj (ULift.up_inj.mp hd)))
    oriented := fun e f hs hd =>
      G.oriented e.down f.down (Sum.inl.inj (ULift.up_inj.mp hs))
        (Sum.inl.inj (ULift.up_inj.mp hd))
    vertex := fun i => (vertex D G i.down).comp down.toLinearMap
    edge := fun e => (edge D G e.down).comp down.toLinearMap
    vertex_finite := fun _ => Set.toFinite _
    edge_finite := fun _ => Set.toFinite _
    onto := ?_
    vertex_lie := fun i x y => vertex_br D G i.down x.down y.down
    edge_lie := fun _ _ _ => rfl
    central := fun x hv he y => ULift.ext (central D G x.down (fun i => hv ⟨i⟩)
      (fun e => he ⟨e⟩) y.down) }⟩
  intro a b _ _
  obtain ⟨x, hv, he⟩ := onto D G (a ∘ ULift.up) (b ∘ ULift.up)
  exact ⟨⟨x⟩, fun i => hv i.down, fun e => he e.down⟩

end Host

/-- From the scalar cubic test to an actual finite-dimensional central extension
and an injective Lie homomorphism. No grading or homogeneity of L is assumed. -/
theorem sufficient [FiniteDimensional K V] [FiniteDimensional K W] [FiniteDimensional K Z]
    (D : Split K L V W Z) (test : ∀ χ, T D.β D.τ χ ∈ J (U D.β)) :
    Embeds.{u,v,w,r} K L true := by
  obtain ⟨G, hG⟩ := exists_gadget D.span_β test
  exact Host.assemble D G hG

end IUCubic
