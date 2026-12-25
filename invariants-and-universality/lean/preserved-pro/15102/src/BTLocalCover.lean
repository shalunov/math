import BTStageForward
import BTStageBack
import BTInterpolate

/-! Finite block coverage is Borel, including on tuples with repetitions.
The family of readers itself need not have any measurable structure. -/
namespace Blocks
variable {k D : Type} [Field k] [AddCommGroup D] [Module k D]
    {lie : Bool} {T : Set (Term k × Term k)} {m n : ℕ}

theorem Stage.read_map (F : Stage k m) (P : Sheet k D ℝ ℕ)
    (v : Fin m → ℝ) (u : F.E.V →ₗ[k] P.U)
    (hom : ∀ x y, u (F.E.op x y) = P.op (u x) (u y))
    (seed : ∀ j, u (F.g j) = P.g (v j.1,j.2))
    (x : Fin (n+1) → Fin m) (r : Fin (n+1)) (w : Fin (n+1) → ℕ) :
    P.data (u (F.basic x r w)) = P.encode n (v ∘ x) r w := by
  unfold Stage.basic Sheet.encode Sheet.entry
  rw [map_word u hom]
  simp only [Function.comp_def,seed]

theorem Stage.reader_of_tests {F : Stage k m} (modl : Models lie T F.E.op)
    {H : (Fin (n+1) → ℝ) → Sheet.Values n ℕ D}
    {f p : F.E.V →ₗ[k] D} {v : Fin m → ℝ} (fit : F.Fits n v f p)
    (read : F.Reads H v f p) :
    ∃ i : Sheet.readers lie T n H, Set.range v ⊆ i.val.region := by
  obtain ⟨P,hp,reg,u,mul,seed,data⟩ := fit.realize modl
  have hmem : P ∈ Sheet.readers lie T n H := by
    refine ⟨hp,?_⟩
    intro y hy
    rw [reg] at hy
    choose x hx using hy
    rw [show y = v ∘ x from (funext hx).symm]
    funext r w
    rw [← F.read_map P v u mul seed x r w,data,read]
  exact ⟨⟨P,hmem⟩,reg.ge⟩

theorem finite_coverage [MeasurableSpace D] [StandardBorelSpace D] [Countable k]
    (hadd : Measurable (fun z : D × D => z.1 + z.2))
    (hsmul : ∀ r : k, Measurable (fun z : D => r • z))
    (he : Exact lie T n) {H : (Fin (n+1) → ℝ) → Sheet.Values n ℕ D}
    (hH : Measurable H) (m : ℕ) :
    MeasurableSet {v : Fin m → ℝ | ∃ i : Sheet.readers lie T n H, Set.range v ⊆ i.val.region} := by
  obtain ⟨F,modl,count,maps⟩ := Stage.local_stage lie T m n H
  obtain ⟨f,mf,correctF⟩ := F.interpolate hadd hsmul he modl hH Prod.fst measurable_fst
  obtain ⟨p,mp,correctP⟩ := F.interpolate hadd hsmul he modl hH Prod.snd measurable_snd
  have eq : {v : Fin m → ℝ | ∃ i : Sheet.readers lie T n H, Set.range v ⊆ i.val.region} =
      {v | F.Fits n v (f v) (p v)} ∩ {v | F.Reads H v (f v) (p v)} := by
    ext v
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨u,mul,seed⟩ := maps v i
      have read (x : Fin (n+1) → Fin m) (r : Fin (n+1)) (w : Fin (n+1) → ℕ) :
          i.val.data (u (F.basic x r w)) = H (v ∘ x) r w := by
        rw [F.read_map i.val v u mul seed, i.property.2 (v ∘ x) (fun t => hi ⟨x t,rfl⟩)]
      have ef : f v = i.val.U.subtype.comp u := correctF v _
        (fun x r w => congrArg Prod.fst (read x r w))
      have ep : p v = i.val.base.comp u := correctP v _
        (fun x r w => congrArg Prod.snd (read x r w))
      change F.Fits n v (f v) (p v) ∧ F.Reads H v (f v) (p v)
      rw [ef,ep]
      exact ⟨F.fits_of_map i.val i.property.1 v u mul seed,read⟩
    · rintro ⟨fit,read⟩
      exact Stage.reader_of_tests modl fit read
  rw [eq]
  exact (F.test_fits f p mf mp n).inter (F.test_reads f p mf mp hH)

theorem local_cover [Countable k] [MeasurableSpace k] [MeasurableSingletonClass k]
    (he : Exact lie T n) {H : (Fin (n+1) → ℝ) → Sheet.Values n ℕ (ℕ → k)}
    (hH : Measurable H) (m : ℕ) :
    MeasurableSet {v : Fin m → ℝ | ∃ i : Sheet.readers lie T n H, Set.range v ⊆ i.val.region} :=
  finite_coverage (d_add k) (d_smul k) he hH m

end Blocks
