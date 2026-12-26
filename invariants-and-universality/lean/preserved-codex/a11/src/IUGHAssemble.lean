import IUGHCodedPhi
import IUGHPartition

/-! Selection and dimension for a Borel family of induced sections.
The forward direction extends each cover to all the isolated vertices.
In the converse direction a single Borel cover at each positive radius
gives simultaneous section codes via the fixed coordinates. -/
namespace IUA11
open Set GH
set_option synthInstance.maxSize 4096

variable {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y] {G : SimpleGraph X} [G.LocallyFinite]

theorem selector_dim (adj : MeasurableSet {p : X × X | G.Adj p.1 p.2})
    (acyc : G.IsAcyclic) (e : Y ≃ᵐ Par × X) {C : Set (Par × X)} (mc : MeasurableSet C) :
    ((∃ g : Par → Certificate, Measurable g ∧ ∀ t, g t ∈ Phi G {x | (t,x) ∈ C}) →
      Dim (fibers G e C) 1) ∧
    ((∃ d, Dim (fibers G e C) d) →
      ∃ g : Par → Certificate, Measurable g ∧ ∀ t, g t ∈ Phi G {x | (t,x) ∈ C}) := by
  have mf : Measurable (fun z : Y × Y => e z.1) := e.measurable.comp measurable_fst
  have ms : Measurable (fun z : Y × Y => e z.2) := e.measurable.comp measurable_snd
  have ma : MeasurableSet {z : Y × Y | (fibers G e C).Adj z.1 z.2} :=
    (measurableSet_eq_fun mf.fst ms.fst).inter ((mc.preimage mf).inter
      ((mc.preimage ms).inter (adj.preimage (mf.snd.prodMk ms.snd))))
  constructor
  · rintro ⟨g,mg,hg⟩
    apply forestDim ma (fibers_acyclic acyc e C) (I := Hue)
    intro r hr
    obtain _|n := r
    · omega
    let S (i : Hue) := {y | e y ∉ C ∨ (e y).2 ∈ read X (g (e y).1 n i)}
    refine ⟨S,?_,?_,?_⟩
    · intro i
      exact (mc.preimage e.measurable).compl.union
        (AP.sections (((mg.comp e.measurable.fst).eval (a := n)).eval (a := i))
          (fun y => (hg (e y).1 n).1 i) e.measurable.snd)
    · intro y
      by_cases hy : e y ∈ C
      · obtain ⟨i,hi⟩ := (hg (e y).1 n).2.1 (e y).2 hy
        exact ⟨i,.inr hi⟩
      exact ⟨(false,false),.inl hy⟩
    intro i
    apply (fibers_fin G e C (n+1) (S i)).mpr
    intro t
    let B := {x | (t,x) ∈ C}
    apply (slice_fin G B _ _).mpr
    have eq : {z : B | z.val ∈ {x | e.symm (t,x) ∈ S i}} =
        {z : B | z.val ∈ read X (g t n i)} := by
      ext z
      have hz : (t,z.val) ∈ C := z.property
      simp [S,hz]
    rw [eq]
    exact (slice_fin G B _ _).mp (fun v => (large_nat _).mp ((hg t n).2.2 i v))
  rintro ⟨d,hd⟩
  choose S mS cov fin using fun n => dimASI ma hd (n+1) (Nat.succ_pos n)
  have sec (n : ℕ) (b : Bool) := sectionCodes (X := X)
    ((mS n b).preimage e.symm.measurable)
  choose f mf' vf hf using sec
  refine ⟨fun t n i => f n i.1 t,Measurable.of_eval fun n =>
    Measurable.of_eval fun i => mf' n i.1,?_⟩
  intro t n
  refine ⟨fun i => vf n i.1 t,?_,?_⟩
  · intro x _
    obtain ⟨b,hb⟩ := cov n (e.symm (t,x))
    exact ⟨(b,false),(hf n b t x).mpr hb⟩
  intro i v
  apply (large_nat _).mpr
  have eq : read X (f n i.1 t) = {x | e.symm (t,x) ∈ S n i.1} := Set.ext (hf n i.1 t)
  dsimp only
  rw [eq]
  exact (fibers_fin G e C (n+1) (S n i.1)).mp (fin n i.1) t v

end IUA11
