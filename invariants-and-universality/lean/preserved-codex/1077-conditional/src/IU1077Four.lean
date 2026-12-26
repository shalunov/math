import IU1077Extension

set_option autoImplicit false
open scoped Classical
namespace IU1077
noncomputable section
open Function MeasureTheory Measure Set Filter

abbrev Bit := Multiplicative (ZMod 2)
abbrev Shots (G : Type) := G → Bool
abbrev Pair (G : Type) := Shots G × Shots G
abbrev Quad (G : Type) := Pair G × Pair G
abbrev pairs (G : Type) := (fair G).prod (fair G)
abbrev quads (G : Type) := (pairs G).prod (pairs G)
variable {G D : Type} [Group G] [Group D]

def two {G : Type} (x : Shots (Bit × G)) : Pair G :=
  (fun g => x (1,g), fun g => x (Multiplicative.ofAdd 1,g))

theorem two_preserves (G : Type) : MeasurePreserving two (fair (Bit × G)) (pairs G) := by
  have h : MeasurePreserving (MeasurableEquiv.curry Bit G Bool)
      (fair (Bit × G)) (Measure.infinitePi fun _ : Bit => fair G) :=
    ⟨MeasurableEquiv.measurable _,infinitePi_map_curry (fun (_ : Bit) (_ : G) => coin)⟩
  have ht : MeasurePreserving (fun x : Bit → Shots G => (x 1,x (Multiplicative.ofAdd 1)))
      (Measure.infinitePi fun _ : Bit => fair G) (pairs G) :=
    ⟨(measurable_pi_apply _).prodMk (measurable_pi_apply _),
      infinitePi_map_eval_prod (P := fun _ : Bit => fair G)
        (show (1 : Bit) ≠ Multiplicative.ofAdd 1 by decide)⟩
  exact ht.comp h

def four {G : Type} : Shots (Bit × Bit × G) → Quad G := Prod.map two two ∘ two

theorem four_preserves (G : Type) :
    MeasurePreserving four (fair (Bit × Bit × G)) (quads G) :=
  ((two_preserves G).prod (two_preserves G)).comp (two_preserves _)

theorem interchange {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun q : (X × X) × X × X => ((q.1.1,q.2.1),(q.1.2,q.2.2)))
      ((μ.prod μ).prod (μ.prod μ)) ((μ.prod μ).prod (μ.prod μ)) := by
  have aa := measurePreserving_prodAssoc μ μ μ
  have ab := measurePreserving_prodAssoc μ μ (μ.prod μ)
  have sw : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) := measurePreserving_swap
  have s := aa.comp ((sw.prod (MeasurePreserving.id μ)).comp (MeasurePreserving.symm _ aa))
  exact (MeasurePreserving.symm _ ab).comp (((MeasurePreserving.id μ).prod s).comp ab)

def simultaneous (g : G) : Pair G → Pair G := Prod.map (shift g) (shift g)

theorem simultaneous_preserves (g : G) :
    MeasurePreserving (simultaneous g) (pairs G) (pairs G) :=
  (shift_preserving g).prod (shift_preserving g)

def simultaneous4 (g : G) : Quad G → Quad G :=
  Prod.map (simultaneous g) (simultaneous g)

theorem four_shift (g : G) (x : Shots (Bit × Bit × G)) :
    four (shift ((1 : Bit),(1 : Bit),g) x) = simultaneous4 g (four x) := by
  simp [four,two,simultaneous4,simultaneous,shift,Prod.map]
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

/-- Ergodicity of the diagonal action on four independent Bernoulli samples. -/
theorem ergodic_four [Infinite D] (i : D →* G) (hi : Injective i)
    (A : Set (Quad G)) (ma : MeasurableSet A)
    (ha : ∀ d, ∀ᵐ x ∂quads G, x ∈ A ↔ simultaneous4 (i d) x ∈ A) :
    quads G A = 0 ∨ quads G Aᶜ = 0 := by
  let j := (MonoidHom.inr Bit (Bit × G)).comp ((MonoidHom.inr Bit G).comp i)
  have : Infinite j.range := Infinite.of_injective j.rangeRestrict (fun _ _ h =>
    hi (congrArg (fun z : j.range => z.val.2.2) h))
  have mp := four_preserves G
  rw [← mp.measure_preimage ma.nullMeasurableSet,
    ← mp.measure_preimage ma.compl.nullMeasurableSet,preimage_compl]
  apply ergodic_shift j.range _ (mp.measurable ma)
  rintro g ⟨d,rfl⟩
  filter_upwards [mp.quasiMeasurePreserving.ae (ha d)] with x hx
  change four x ∈ A ↔ four (shift ((1 : Bit),(1 : Bit),i d) x) ∈ A
  rw [four_shift]
  exact hx

end
end IU1077
