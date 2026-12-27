import TwoSided1796

/-! Evaluate the coefficient names on the Cohen cube. The same index set of
generators works at every point. Completion and both estimates are provided
by the original guest library. -/
noncomputable section
namespace FixedCardinal.SectionHost
open Cardinal IU1631 IU179 UniformSpace UniformSpace.Completion
open InvariantsUniversality.ModelHistory
universe u
abbrev Label := Color K.{u}
abbrev Field := Guest Label.{u}

variable {Γ : Type u}

def Guest.tgroup (V : Guest Γ) (z : Point.{u}) : TGroup.{u} where
  X := Multiplicative (V.E z)

def Primes (q : ℕ) (V : Guest Γ) : Prop :=
  ∀ z, metricAbelianClass fixedTheta (V.tgroup z) ∧
    AddMonoid.exponent (V.E z) = q ∧ ∀ x : (V.tgroup z).X, x ^ q = 1

def RealSpaces (p : ℝ) (V : Guest Γ) : Prop :=
  ∀ z, ∃ _s : NormedSpace ℝ (V.E z),
    (∃ S : Set (V.E z), Dense S ∧ #S ≤ fixedTheta) ∧
    ClarksonHost.RealClarkson p (V.E z) ∧ UniformConvexSpace (V.E z)

def Listed (V : Field.{u}) : Prop := ∀ z, DenseRange (V.v z)

def Small (V : Guest Γ) := ∀ z, ∃ s : Set (V.E z), Dense s ∧ #s ≤ fixedTheta

variable {X : Axis.{u}} (A : BitTable X)

theorem primeField (hx : ∀ m i, #(X m i) ≤ fixedTheta)
    (hne : ∀ m, Nonempty (∀ i, X m i)) (q : ℕ) (hq : q.Prime) :
    ∃ V : Guest (Gen X), Primes q V ∧ Small V ∧
      ∀ z, Records (sample A z) 4 (V.v z) := by
  have ht := theta_uncountable.{u}.le
  have point (z : Point.{u}) :
      ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : CompleteSpace E) (v : Gen X → E),
        Records (sample A z) 4 v ∧ AddMonoid.exponent E = q ∧
        (∀ x : E, q • x = 0) ∧ (∃ s : Set E, Dense s ∧ #s ≤ fixedTheta) := by
    let T := sample A z
    let _ := primeNorm T.allowed T.single T.scale T.scale_pos q
    let S := T.Coord →₀ ZMod q
    have nz : Nonempty T.Coord := ⟨⟨(0,0),0,erase (hne 0).some 0⟩⟩
    obtain ⟨ex,zero⟩ := exponentFromDense hq (toCompl (α := S)) denseRange_coe
      (coe_injective S) nz
    exact ⟨Completion S,inferInstance,inferInstance,_,(T.primeRecords q hq).completion,
      ex,zero,Set.range (coe' : S → Completion S),denseRange_coe,
      mk_range_le.trans (zmodSupports ht (T.card ht hx) q hq)⟩
  choose E g c v rec ex zero sm using point
  let V : Guest (Gen X) := @Guest.mk _ E g c v
  refine ⟨V,?_,sm,rec⟩
  intro z
  obtain ⟨s,ds,cs⟩ := sm z
  have hw := weight_iff.mpr (weightFromDense ht ds cs)
  refine ⟨⟨hw,(inferInstance : TopologicalSpace.MetrizableSpace (E z)),?_⟩,ex z,?_⟩
  · exact fun (x y : Multiplicative (E z)) => mul_comm x y
  · exact fun (x : Multiplicative (E z)) => congrArg Multiplicative.ofAdd (zero z x.toAdd)

theorem realField (hx : ∀ m i, #(X m i) ≤ fixedTheta) (p : ℝ) (hp : 2 < p) :
    ∃ V : Guest (Gen X), RealSpaces p V ∧ Small V ∧
      ∀ z, Records (sample A z) p (V.v z) := by
  have ht := theta_uncountable.{u}.le
  have point (z : Point.{u}) :
      ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : CompleteSpace E) (v : Gen X → E),
        Records (sample A z) p v ∧ ∃ _s : NormedSpace ℝ E,
        (∃ S : Set E, Dense S ∧ #S ≤ fixedTheta) ∧
          ClarksonHost.RealClarkson p E ∧ UniformConvexSpace E := by
    let T := sample A z
    let _ := realNorm T.allowed T.single T.scale T.scale_pos p hp
    let _ := realSpace T.allowed T.single T.scale T.scale_pos p hp
    let S := T.Coord →₀ ℝ
    have hc := clarksonCompletion hp
      (realClarkson T.allowed T.down T.single T.scale T.scale_pos p hp)
    refine ⟨Completion S,inferInstance,inferInstance,_,(T.realRecords p hp).completion,
      inferInstance,
      densityFromSingles ht (T.card ht hx) (toComplₗᵢ (𝕜 := ℝ) (E := S)).toLinearMap denseRange_coe,
      ?_,clarksonUniformConvex hp hc⟩
    simpa only [ClarksonHost.RealClarkson,one_div] using hc
  choose E g c v rec good using point
  exact ⟨@Guest.mk _ E g c v,good,fun z => (good z).choose_spec.1,rec⟩

end FixedCardinal.SectionHost
