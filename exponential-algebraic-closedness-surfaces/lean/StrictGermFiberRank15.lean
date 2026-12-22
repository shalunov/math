module
public import StrictSimultaneousFibers15

@[expose] public section
noncomputable section
open Set Filter Cardinal MvPolynomial
open scoped Classical Topology
namespace EAC.ResultI.StrictCone
variable {n d k r : ℕ} {W : Set (Point n)}

/-- Any field-valued tuple satisfying the ideal of the complex point set,
    not necessarily its generic point, inherits the same dimension upper
    bound. In particular this applies to a germ function field. -/
theorem fieldTuple_degree_bound {L : Type} [Field L] [Algebra ℂ L] {X : Set (Point n)}
    (upper : ¬AtLeast X Prod.snd (d+1)) (z : Fin n → L)
    (rel : ∀ P : MvPolynomial (Fin n) ℂ, (∀ p∈X, eval p.2 P=0) → aeval z P=0) :
    Algebra.trdeg ℂ (IntermediateField.adjoin ℂ (range z)) ≤ d := by
  rw [EAC.ResultI.Count.HP.Path.Relative.degree_eq_rank]
  by_contra! too
  apply upper
  obtain ⟨B,hB⟩ := (geom L).exists_isBasis (range z) (by simp [geom,AlgebraicIndependent.matroid_e])
  have card : #(Fin (d+1)) ≤ #B := by
    rw [hB.cardinalMk_eq_cRk,mk_fin,Nat.cast_add,Nat.cast_one]
    exact natCast_add_one_le_iff.mpr too
  obtain ⟨u⟩ := (Cardinal.le_def _ _).mp card
  choose j hj using fun i => hB.subset (u i).property
  have inj : Function.Injective j := fun a b e => u.injective (Subtype.ext ((hj a).symm.trans (e ▸ hj b)))
  refine ⟨⟨j,inj⟩,?_⟩
  intro f hf hz t
  obtain ⟨P,hP⟩ := as_polynomial hf
  simp_rw [hP] at hz ⊢
  have vanish : aeval z (rename j P)=0 := rel _ (fun p hp => (reindex_C p.2 j P).trans (hz p hp))
  rw [aeval_rename] at vanish
  have eq : z ∘ j = fun i => (u i).val := funext hj
  change aeval (z ∘ j) P = 0 at vanish
  rw [eq] at vanish
  have ind := (show AlgebraicIndependent ℂ ((↑) : B → L) from hB.indep).comp u u.injective
  rw [ind.eq_zero_of_aeval_eq_zero _ vanish,map_zero]

/-- Actual ideal of a parametric torus-coordinate germ: a polynomial vanishes
    in this ideal if and only if it evaluates identically to zero eventually
    on the chosen filter (complex analytic germs use the neighbourhood
    filter; punctured branches and restricted fibres use their own filters). -/
def torusGermIdeal {T : Type} (μ : Filter T) (y : T → Point n) : Ideal (MvPolynomial (Fin n) ℂ) :=
  RingHom.ker ((Germ.coeRingHom (R := ℂ) μ).comp (aeval (R := ℂ) (fun i t => (y t).2 i)).toRingHom)

theorem mem_torusGermIdeal {T : Type} (μ : Filter T) (y : T → Point n) (P : MvPolynomial (Fin n) ℂ) :
    P ∈ torusGermIdeal μ y ↔ ∀ᶠ t in μ, eval (y t).2 P = 0 := by
  let x (i : Fin n) := fun t => (y t).2 i
  have e (t) : (aeval x P) t = eval (y t).2 P :=
    (comp_aeval_apply x (Pi.evalAlgHom ℂ (fun _ : T => ℂ) t) P).trans (congrFun (aeval_eq_eval _) P)
  change Germ.ofFun (aeval x P) = Germ.ofFun (fun _ : T => (0:ℂ)) ↔ _
  rw [Germ.coe_eq]
  exact eventually_congr (Eventually.of_forall (fun t => by change ((aeval x P) t = 0) ↔ _; rw [e]))

theorem simultaneous_character_germ_degree {ι : Type} [Countable ι] (hc : ClosedG W) (hir : Irred W)
    (upper : ¬ AtLeast W Prod.snd (d+1)) (Q : ι → MvPolynomial (Signals n) ℂ)
    (hn : ∀ i, ∃ p ∈ W, eval (signals p) (Q i) ≠ 0) :
    ∃ w ∈ W, (∀ i, eval (signals w) (Q i) ≠ 0) ∧
      ∀ k r (A : Rows k n), CharDim W A r →
      ∀ (T : Type) (μ : Filter T) (y : T → Point n),
      (∀ᶠ t in μ, y t ∈ W ∧ monMap A (y t).2 = monMap A w.2) →
      ∀ (L : Type) [Field L] [Algebra ℂ L] (z : Fin n → L),
      torusGermIdeal μ y ≤ RingHom.ker (aeval z).toRingHom →
      Algebra.trdeg ℂ (IntermediateField.adjoin ℂ (range z)) ≤ (d-r:ℕ) := by
  obtain ⟨w,hw,hQ,all⟩ := simultaneous_character_fibers hc hir upper Q hn
  refine ⟨w,hw,hQ,?_⟩
  intro k r A rank T μ y germ L _ _ z kills
  apply fieldTuple_degree_bound (all k r A rank (d-r+1) (by omega)) z
  intro P hP
  exact kills ((mem_torusGermIdeal μ y P).mpr (germ.mono (fun t ht => hP (y t) ht)))

end EAC.ResultI.StrictCone
end
