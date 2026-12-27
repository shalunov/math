import IU234Density

/-! Conditional assembly of Least-Supports.tex 769–870, ls:cor:resamplebudgets.
DensityDock, GraphDock and Forwarded record the absent frozen inputs explicitly. -/
open Set Function Topology Filter MeasureTheory
open InvariantsUniversality.ThirdPower InvariantsUniversality.PrimeExtension
noncomputable section
namespace IU234
universe u v

/-- The identity competitor is a literal Borel reduction into the given target.
Its witnesses are supplied directly by the original observation. -/
theorem identity_competitor {E : Tape → Tape → Prop} {P : ER.{0} → Type 1}
    (erase : Erases.{0,0} E P) (R : ER.{0}) (p : P R) : Perp E R.rel := by
  intro f mf hom
  let o : Row E P :=
    { R := R
      f := f
      mf := mf
      hom := hom
      J := Unit
      F := fun _ => R
      g := fun _ => id
      mg := fun _ => measurable_id
      red := fun _ _ _ => Iff.rfl
      prod := fun _ => p }
  have loc : Local E R R f id := by
    intro _
    let : PolishSpace Tape := polish_tape
    have total : ∀ x, x ∈ collision R R f id := fun x => ⟨f x,R.eqv.refl _⟩
    refine ⟨?_, fun x y _ => iff_of_true (total x) (total y),
      f,fun _ op => (mf op.measurableSet).baireMeasurableSet,hom,fun _ _ => R.eqv.refl _⟩
    rw [eq_univ_of_forall total]
    exact MeasurableSet.univ.analyticSet
  obtain ⟨h,⟨cont,_,red,_⟩,out⟩ := assemble erase (fun _ : Unit => o)
    (fun _ _ => loc) univ univ_mem
  refine ⟨h,cont.measurable,red,?_⟩
  rcases out () with ⟨z,hz⟩ | avoid
  · exact fun x y => R.eqv.trans (hz x) (R.eqv.symm (hz y))
  · exact (avoid zero () (f (h zero)) (R.eqv.refl _)).elim

def harmonicTarget (g : GraphDock) : ER.{0} :=
  @ER.mk Tape _ polish_tape _ _ E2 g.harmonicEquivalence g.harmonicRank.measurableSet

def harmonicProduct (g : GraphDock) : SigmaProduct (harmonicTarget g) where
  K := Unit
  D := fun _ => harmonicTarget g
  rank := fun _ => g.harmonicRank.mono (by exact_mod_cast (show (2 : ℕ) ≤ 3 by decide))
  q := fun x _ => x
  borel := Measurable.of_eval fun _ => measurable_id
  red := fun _ _ => ⟨fun h _ => h,fun h => h ()⟩

theorem density_equivalence (d : DensityDock) : Equivalence Ed := by
  have eq : Ed = d.I.Rel := funext fun _ => funext fun _ => propext (d.membership _).symm
  rw [eq]
  exact ⟨d.I.rel_refl,d.I.rel_symm,d.I.rel_trans⟩

def densityTarget (d : DensityDock) (g : GraphDock) : ER.{0} :=
  @ER.mk Tape _ polish_tape _ _ Ed (density_equivalence d) g.densityBorel

def dyadicSpec (g : GraphDock) : VSpec.{0} :=
  @VSpec.mk Word g.met g.polish (fun _ => inferInstance) g.borel

theorem dyadic_red (g : GraphDock) : Red Ed (dyadicSpec g).V blocks := by
  intro x y
  change Ed x y ↔ Tendsto
    (fun k => @dist _ (g.met k).toDist (blocks x k) (blocks y k)) atTop (𝓝 0)
  simp only [g.normalized]
  exact g.dyadic x y

def densityProduct (d : DensityDock) (g : GraphDock) : VProduct (densityTarget d g) where
  K := Unit
  D := fun _ => dyadicSpec g
  q := fun x _ => blocks x
  borel := Measurable.of_eval fun _ => g.measurable
  red := fun x y => ⟨fun h _ => (dyadic_red g x y).mp h,fun h => (dyadic_red g x y).mpr (h ())⟩

/-- The final two directions do not need a general collision or selection provider. -/
theorem directed (d : DensityDock) (g : GraphDock) :
    Perp Ed E2 ∧ Perp E2 Ed :=
  ⟨identity_competitor (density_products d) (harmonicTarget g) (harmonicProduct g),
    identity_competitor (weighted_products harmonic) (densityTarget d g) (densityProduct d g)⟩

/-- Corollary 2.3.4, conditional on the separately owned literal inputs only. -/
theorem printed_simultaneous_separation_2_3_4
    (density : DensityDock) (graphs : GraphDock)
    (localD : Forwarded.{u} Ed) (localW : ∀ w, Forwarded.{u} (Ew w)) :
    Simultaneous.{u,v} Ed SigmaProduct ∧
    (∀ w : Weights, Simultaneous.{u,v} (Ew w) VProduct) ∧
    Perp Ed (Ew harmonic) ∧ Perp (Ew harmonic) Ed :=
  ⟨from_forwarded (density_products density) localD,
    fun w => from_forwarded (weighted_products w) (localW w), directed density graphs⟩

end IU234
