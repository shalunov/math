module
public import ShkarinHostFamilyLowerExact

@[expose] public section
open scoped Classical Cardinal Topology
open Cardinal
namespace IU.Root.Ch17.JointGroups
noncomputable section

abbrev ShkarinRawCode := Set ℝ × Set (ℝ × ℝ × ℝ) × (ℕ → Set ℝ)

structure ShkarinPresentation (H : ShkarinHost) where
  lab : H.carrier ↪ ℝ
  base : ℕ → Set H.carrier
  isBasis : letI := H.topology; TopologicalSpace.IsTopologicalBasis (Set.range base)

theorem ShkarinPresentation.exists_for (H : ShkarinHost) : Nonempty (ShkarinPresentation H) := by
  let _ : TopologicalSpace H.carrier := H.topology
  let _ : SecondCountableTopology H.carrier := H.secondCountable
  obtain ⟨b,hb⟩ := TopologicalSpace.exists_seq_basis H.carrier
  let e : H.carrier ↪ ℝ :=
    Classical.choice ((Cardinal.le_def _ _).mp (H.card_le.trans_eq Cardinal.mk_real.symm))
  exact ⟨⟨e,b,hb⟩⟩

def ShkarinPresentation.raw {H : ShkarinHost} (P : ShkarinPresentation H) : ShkarinRawCode :=
  letI := H.group
  (Set.range P.lab,{t | ∃ x y, P.lab x = t.1 ∧ P.lab y = t.2.1 ∧ P.lab (x*y) = t.2.2},
    fun n => P.lab '' P.base n)

theorem ShkarinPresentation.raw_reflection {G H : ShkarinHost}
    (P : ShkarinPresentation G) (Q : ShkarinPresentation H) (h : P.raw = Q.raw) :
    G.receives H := by
  let _ : Group G.carrier := G.group
  let _ : Group H.carrier := H.group
  let _ : TopologicalSpace G.carrier := G.topology
  let _ : TopologicalSpace H.carrier := H.topology
  let hcar : Set.range P.lab = Set.range Q.lab := congrArg Prod.fst h
  let e := (Equiv.ofInjective P.lab P.lab.injective).trans
    ((Set.equivOfEq hcar).trans (Equiv.ofInjective Q.lab Q.lab.injective).symm)
  have hcode (x : G.carrier) : Q.lab (e x) = P.lab x := by
    have he := (Equiv.ofInjective Q.lab Q.lab.injective).apply_symm_apply
      ((Set.equivOfEq hcar) ((Equiv.ofInjective P.lab P.lab.injective) x))
    exact congrArg Subtype.val he
  have hmul : ∀ x y, e (x*y) = e x * e y := by
    intro x y
    have hPt : (P.lab x,P.lab y,P.lab (x*y)) ∈ P.raw.2.1 := ⟨x,y,rfl,rfl,rfl⟩
    rw [h] at hPt
    obtain ⟨a,b,ha,hb,hab⟩ := hPt
    have ha' : a = e x := Q.lab.injective (ha.trans (hcode x).symm)
    have hb' : b = e y := Q.lab.injective (hb.trans (hcode y).symm)
    subst a; subst b
    exact Q.lab.injective ((hcode (x*y)).trans hab.symm)
  have hbasis (n : ℕ) (x : G.carrier) : x ∈ P.base n ↔ e x ∈ Q.base n := by
    have h' : P.lab '' P.base n = Q.lab '' Q.base n := congrArg (fun r : ShkarinRawCode => r.2.2 n) h
    constructor
    · intro hx
      have hip : P.lab x ∈ P.lab '' P.base n := ⟨x,hx,rfl⟩
      rw [h'] at hip
      obtain ⟨z,hz,hz'⟩ := hip
      have hz'' := Q.lab.injective (hz'.trans (hcode x).symm)
      exact hz'' ▸ hz
    · intro hx
      have hiq : Q.lab (e x) ∈ Q.lab '' Q.base n := ⟨e x,hx,rfl⟩
      rw [← h',hcode] at hiq
      obtain ⟨z,hz,hz'⟩ := hiq
      exact (P.lab.injective hz') ▸ hz
  have he : Continuous e := by
    apply Q.isBasis.continuous_iff.mpr
    rintro _ ⟨n,rfl⟩
    have hp : e ⁻¹' Q.base n = P.base n := Set.ext (fun x => (hbasis n x).symm)
    rw [hp]
    exact P.isBasis.isOpen ⟨n,rfl⟩
  have hes : Continuous e.symm := by
    apply P.isBasis.continuous_iff.mpr
    rintro _ ⟨n,rfl⟩
    have hp : e.symm ⁻¹' P.base n = Q.base n := by
      ext x
      change e.symm x ∈ P.base n ↔ x ∈ Q.base n
      exact (hbasis n (e.symm x)).trans (by rw [Equiv.apply_symm_apply])
    rw [hp]
    exact Q.isBasis.isOpen ⟨n,rfl⟩
  let F : G.carrier ≃* H.carrier := ⟨e,hmul⟩
  let E : G.carrier ≃ₜ H.carrier := ⟨e,he,hes⟩
  exact ⟨F.toMonoidHom,E.isEmbedding⟩

theorem shkarin_rawCode_card : Cardinal.mk ShkarinRawCode ≤ 2 ^ (𝔠 : Cardinal) := by
  have h0 : ℵ₀ ≤ (𝔠 : Cardinal.{0}) := Cardinal.aleph0_le_continuum
  have h1 := h0.trans (Cardinal.cantor (𝔠 : Cardinal.{0})).le
  have hPow : ((2 : Cardinal.{0}) ^ 𝔠) ^ ℵ₀ = 2 ^ 𝔠 := by
    rw [← Cardinal.power_mul,Cardinal.mul_eq_left h0 h0 (ne_of_gt Cardinal.aleph0_pos)]
  simp only [Cardinal.mk_prod,Cardinal.mk_set,Cardinal.mk_arrow,Cardinal.lift_id,
    Cardinal.mk_real,Cardinal.mk_nat,Cardinal.mul_eq_self h0]
  rw [hPow,Cardinal.mul_eq_self h1,Cardinal.mul_eq_self h1]

def ShkarinValidRaw (r : ShkarinRawCode) : Prop :=
  ∃ G : ShkarinHost, G.isAbelian ∧ ∃ P : ShkarinPresentation G, P.raw = r

theorem shkarin_internal_cover_upper :
    ∃ (I : Type) (H : I → ShkarinHost), Cardinal.mk I ≤ 2 ^ (𝔠 : Cardinal) ∧
      (∀ i, (H i).isAbelian) ∧ ∀ G : ShkarinHost, G.isAbelian → ∃ i, G.receives (H i) := by
  let I := {r : ShkarinRawCode // ShkarinValidRaw r}
  let H (i : I) : ShkarinHost := i.property.choose
  refine ⟨I,H,(Cardinal.mk_subtype_le _).trans shkarin_rawCode_card,fun i => i.property.choose_spec.1,?_⟩
  intro G hG
  obtain ⟨P⟩ := ShkarinPresentation.exists_for G
  let i : I := ⟨P.raw,⟨G,hG,P,rfl⟩⟩
  obtain ⟨Q,hQ⟩ := i.property.choose_spec.2
  exact ⟨i,P.raw_reflection Q hQ.symm⟩

#print axioms shkarin_internal_cover_upper
end
end IU.Root.Ch17.JointGroups
