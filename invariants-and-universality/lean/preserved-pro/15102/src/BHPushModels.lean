import BHFactor

/-! A copy of the ground field with zero multiplication occurs inside
an exact-class witness. Powers of that line supply the central summand. -/
namespace Blocks
universe u
variable {k A D : Type u} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup D] [Module k D] {m : A →ₗ[k] A →ₗ[k] A}
  {lie : Bool} {T : Set (Term k × Term k)} {n : ℕ}

theorem zero_line_models (he : Exact lie T n) :
    Models lie T (0 : k →ₗ[k] k →ₗ[k] k) := by
  obtain ⟨M,am,mm,q,hq,v,hv⟩ := he.2
  let z := word q n v
  have hz : z ∈ TopLayer q n := Submodule.subset_span (Set.mem_range_self v)
  have kill := ann_top hq.1 (he.1 M q hq) z hz
  let f := LinearMap.toSpanSingleton k M z
  have inj : Function.Injective f := smul_left_injective k hv
  refine models_of_separating hq (fun _ : PUnit.{u+1} => f) ?_
    (fun _ _ h => inj (h PUnit.unit))
  intro _ x y
  change f 0 = q (x • z) (y • z)
  rw [map_zero,map_smul,(kill _).2,smul_zero]

theorem zero_product_models (he : Exact lie T n) :
    Models lie T (0 : D →ₗ[k] D →ₗ[k] D) := by
  let c := Module.Free.chooseBasis k D
  refine models_of_separating (zero_line_models he) c.coord ?_ ?_
  · intro i _ _
    exact map_zero _
  · intro x y h
    apply c.repr.injective
    exact Finsupp.ext (fun i => h i)

def centralSum (m : A →ₗ[k] A →ₗ[k] A) (D : Type u) [AddCommGroup D] [Module k D] :
    (A × D) →ₗ[k] (A × D) →ₗ[k] (A × D) :=
  (m.compl₁₂ (LinearMap.fst k A D) (LinearMap.fst k A D)).compr₂ (LinearMap.inl k A D)

theorem centralSum_models (he : Exact lie T n) (hm : Models lie T m) :
    Models lie T (centralSum m D) := by
  have hz := zero_product_models (D := D) he
  refine ⟨?_,?_⟩
  · have law := hm.1
    unfold Width.Law at *
    split at law
    · next h =>
      rw [ite_eq_left h]
      refine ⟨fun x => Prod.ext (law.1 x.1) rfl,fun x y z => ?_⟩
      exact Prod.ext (law.2 x.1 y.1 z.1) (by change (0:D) + 0 + 0 = 0; simp)
    · next h =>
      rw [ite_eq_right h]
      exact fun x y z => Prod.ext (law x.1 y.1 z.1) rfl
  · intro e heq v
    let p := LinearMap.fst k A D
    let q := LinearMap.snd k A D
    have mp (x y) : p (centralSum m D x y) = m (p x) (p y) := rfl
    have mq (x y) : q (centralSum m D x y) = (0 : D →ₗ[k] D →ₗ[k] D) (q x) (q y) := rfl
    apply Prod.ext
    · exact (map_eval p mp v e.1).trans ((hm.2 e heq _).trans (map_eval p mp v e.2).symm)
    · exact (map_eval q mq v e.1).trans ((hz.2 e heq _).trans (map_eval q mq v e.2).symm)

end Blocks
