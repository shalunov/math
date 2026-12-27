import IU234DensityIdeal
import IU233

/-! The published category criterion on actual density rows. Reindex only
the countable indexing types, including empty ones, to fit §2.3.3. -/
open Set Filter Topology Function
open InvariantsUniversality.PrimeExtension InvariantsUniversality.Resampling
open scoped Classical
noncomputable section
namespace IU234.Direct

universe u v

def code (A : Type u) [Countable A] : A → ℕ :=
  Classical.choose (Countable.exists_injective_nat A)

def decode (A : Type u) [Countable A] : range (code A) ≃ A :=
  (Equiv.ofInjective (code A) (Classical.choose_spec (Countable.exists_injective_nat A))).symm

def rival (o : Row.{u} Ed SigmaProduct) (j : o.J) :
    Collision.Competitor o.R.rel .sigma 3 where
  D := (o.F j).X
  F := (o.F j).rel
  equivF := (o.F j).eqv
  g := o.g j
  mg := o.mg j
  reduces := o.red j
  N := range (code (o.prod j).K)
  Z := fun i => ((o.prod j).D (decode _ i)).X
  G := fun i => ((o.prod j).D (decode _ i)).rel
  equivG := fun i => ((o.prod j).D (decode _ i)).eqv
  rankG := fun i => (o.prod j).rank (decode _ i)
  read := fun y i => (o.prod j).q y (decode _ i)
  mread := Measurable.of_eval fun i => (measurable_pi_apply (decode _ i)).comp (o.prod j).borel
  product := by
    intro a b
    rw [(o.prod j).red]
    refine ⟨fun h i => h (decode _ i),fun h k => ?_⟩
    obtain ⟨i,rfl⟩ := (decode (o.prod j).K).surjective k
    exact h i

def trial (o : Row.{u} Ed SigmaProduct) :
    Collision.Trial.{0,u} (fun _ => Bool) ideal .sigma 3 where
  Y := o.R.X
  R := o.R.rel
  equivR := o.R.eqv
  borelR := o.R.graph
  f := o.f
  mf := o.mf
  obs := o.hom
  J := range (code o.J)
  c := fun i => rival o (decode o.J i)

theorem density_alternative (o : Row.{u} Ed SigmaProduct) :
    (∃ z, Placement.ClassAt o z) ∨ ∀ j, IsMeagre (o.A j) := by
  let : PolishSpace Bool := inferInstance
  have pos : (1 : Ordinal.{0}) ≤ 3 := by exact_mod_cast (show (1:ℕ) ≤ 3 by decide)
  have cnt : (3 : Ordinal.{0}) < Ordinal.omega 1 := by
    simpa using (Ordinal.natCast_lt_omega0 3).trans Ordinal.omega0_lt_omega_one
  have thm := (Collision.printed_collapse_or_avoidance_2_3_3.{0,u}
    ideal ideal_proper ideal_fin 3 pos cnt .sigma (fun _ => Bool)).1 (fun _ => inferInstance)
  rcases thm.1.mp (no_extension ideal (fun _ => Iff.rfl)) (trial o) with ⟨z,hz⟩|av
  · exact Or.inl ⟨z,hz.mono fun _ h => o.R.eqv.symm h⟩
  · right
    intro j
    obtain ⟨i,rfl⟩ := (decode o.J).surjective j
    exact av.mono fun _ h ⟨y,hy⟩ => h i y hy

/-- The schedule returned by the first-free transport is now unconditional. -/
theorem density_scheduled {I : Type v} [Countable I] (o : I → Row.{u} Ed SigmaProduct)
    (C : Set Tape) (hc : C ∈ residual Tape) :
    ∃ (U : ℕ → Set Tape) (s : Placement.Schedule U),
      Copy Ed C s.map ∧ ∀ i, (o i).result s.map := by
  obtain ⟨U,s,_,cp,_,h⟩ := Placement.transport o C hc
  exact ⟨U,s,cp,fun i => h i (density_alternative (o i))⟩

theorem density : Simultaneous.{u,v} Ed SigmaProduct := by
  intro I _ o C hc
  obtain ⟨_,s,h⟩ := density_scheduled o C hc
  exact ⟨s.map,h⟩

end IU234.Direct
