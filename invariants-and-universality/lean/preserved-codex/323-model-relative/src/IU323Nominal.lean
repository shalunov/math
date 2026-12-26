import CanonicalEquivalences
open Classical
noncomputable section
namespace IU323
namespace Nominal
universe u
variable {T : Type} {Y : Type u} {arity : T → Nat}
variable {G : CE.System T} {A B : CE.Shape T}
variable {maps : CE.Family arity Y} {e : CE.Small → CE.Large}

/-- The original fiber on the pullback. Each side has distinct coordinates.
There is no disjointness restriction across the two tuples. -/
def level (maps : CE.Family arity Y) (e : CE.Small → CE.Large) (t : T) (y : Y) :=
  {s : Fin (arity t) → CE.Small | Function.Injective s ∧ maps t (e ∘ s) = y}

def readout (G : CE.System T) (A : CE.Shape T) := (G.intersections A).choose
def measure (G : CE.System T) (x : CE.X A) (v : (G.M A).Q) : Set CE.C :=
  ⋂ i ∈ (readout G A v).val, x.row i

theorem measure_spec (x : CE.X A) (v : (G.M A).Q) (r : CE.C) :
    r ∈ measure G x v ↔ v ⊓ (G.M A).q (x.col r) = v := by
  unfold measure readout
  rw [← (G.intersections A).choose_spec x v]; rfl

/-- A single permitted isomorphism compares every principal-filter test,
including when the two tags and arities differ. -/
theorem matchTests (x : CE.X A) (z : CE.X B) :
    G.matchOn x z ↔ ∃ σ : (G.M A).Iso (G.M B), G.allow σ ∧
      ∀ v, measure G x v = measure G z (σ.e v) := by
  constructor
  · rintro ⟨σ,h,k⟩
    refine ⟨σ,h,fun v => Set.ext fun r => ?_⟩
    have b : (G.M B).q (z.col r) = σ.e ((G.M A).q (x.col r)) := congrFun k r
    rw [measure_spec,measure_spec,b,← σ.meet,σ.e.injective.eq_iff]
  · rintro ⟨σ,h,k⟩
    refine ⟨σ,h,funext fun r => ?_⟩
    let a := (G.M A).q (x.col r)
    let b := (G.M B).q (z.col r)
    have m (v : (G.M A).Q) : σ.e v ⊓ σ.e a = σ.e v ↔ σ.e v ⊓ b = σ.e v := by
      rw [← σ.meet,σ.e.injective.eq_iff]
      exact (measure_spec x v r).symm.trans ((Set.ext_iff.mp (k v) r).trans
        (measure_spec z (σ.e v) r))
    have f := (m a).mp ((G.M B).laws.1 _)
    obtain ⟨v,hv⟩ := σ.e.surjective b
    have mv := m v
    rw [hv] at mv
    have d := mv.mpr ((G.M B).laws.1 _)
    exact d.symm.trans (((G.M B).laws.2.1 b (σ.e a)).trans f)

theorem levelTests (h : CE.Classifies G maps e) {t u : T} (y : Y)
    {s : Fin (arity t) → CE.Small} (hs : s ∈ level maps e t y)
    (r : Fin (arity u) → CE.Small) :
    r ∈ level maps e u y ↔ Function.Injective r ∧
      ∃ σ : (G.M (CE.tagged t (fun i => (s i).val))).Iso
        (G.M (CE.tagged u (fun i => (r i).val))), G.allow σ ∧
        ∀ v, measure G (CE.input t s) v = measure G (CE.input u r) (σ.e v) := by
  rw [← matchTests,← h t u s r,hs.2]
  exact and_congr_right fun _ => eq_comm

theorem nominalBinding [Countable T] (upstream : CE.ColorCopy) (hf : CE.BorelMixed maps) :
    ∃ e, CE.IsCopy e ∧ ∃ G, CE.Classifies G maps e ∧
      ∀ t u y (s : Fin (arity t) → CE.Small), s ∈ level maps e t y →
      ∀ r : Fin (arity u) → CE.Small, r ∈ level maps e u y ↔ Function.Injective r ∧
        ∃ σ : (G.M (CE.tagged t (fun i => (s i).val))).Iso
          (G.M (CE.tagged u (fun i => (r i).val))), G.allow σ ∧
          ∀ v, measure G (CE.input t s) v = measure G (CE.input u r) (σ.e v) := by
  obtain ⟨e,h,G,k⟩ := CE.eqcanon_of_colorCopy upstream hf
  exact ⟨e,h,G,k,fun _ _ y _ hs r => levelTests k y hs r⟩

end Nominal

end IU323
