import IU921TypicalDomain
import Mathlib.Computability.RE

open Set Filter MeasureTheory Topology
open InvariantsUniversality.RowPermutation (Ω μ C)

namespace InvariantsUniversality.TypicalConstantSelection

abbrev Word := List ℕ
abbrev Bits := List Bool

def pref {α : Type} (x : ℕ → α) (n : ℕ) := (List.range n).map x

@[simp] theorem plen {α : Type} (x : ℕ → α) (n : ℕ) : (pref x n).length = n := by
  simp [pref]

@[simp] theorem pget {α : Type} (x : ℕ → α) (n i : ℕ) (hi : i < (pref x n).length) :
    (pref x n)[i] = x i := by simp [pref]

theorem pref_eq {α : Type} {x y : ℕ → α} {n : ℕ} :
    pref x n = pref y n ↔ ∀ i < n, x i = y i := by
  constructor
  · intro h i hi
    have hx : i < (pref x n).length := by simpa using hi
    have hy : i < (pref y n).length := by simpa using hi
    rw [← pget x n i hx, ← pget y n i hy]
    congr
  · intro h
    apply List.ext_getElem (by simp)
    intro i hi _
    simpa using h i (by simpa using hi)

theorem ptake {α : Type} (x : ℕ → α) {m n : ℕ} (h : m ≤ n) :
    (pref x n).take m = pref x m := by
  apply List.ext_getElem (by simp [h])
  intro i hi _
  simp

theorem pcyl {α : Type} (x : ℕ → α) (n : ℕ) :
    PiNat.cylinder x n = {y | pref y n = pref x n} := by
  ext y
  exact PiNat.mem_cylinder_iff.trans pref_eq.symm

theorem patch {α : Type} [TopologicalSpace α] [DiscreteTopology α] {x : ℕ → α}
    {S : Set (ℕ → α)} (h : S ∈ 𝓝 x) : ∃ n, PiNat.cylinder x n ⊆ S := by
  obtain ⟨U,⟨z,n,rfl⟩,hx,hu⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => α)).mem_nhds_iff.mp h
  exact ⟨n, by rwa [PiNat.mem_cylinder_iff_eq.mp hx]⟩

def flat (x : Ω) (n : ℕ) : Bool := x (Nat.unpair n).1 (Nat.unpair n).2

def unflat (b : C) (i j : ℕ) := b (Nat.pair i j)

@[simp] theorem flat_unflat (b : C) : flat (unflat b) = b := by
  funext n
  simp [flat, unflat, Nat.pair_unpair]

@[simp] theorem unflat_flat (x : Ω) : unflat (flat x) = x := by
  funext i j
  simp [flat, unflat]

def tapes : Ω ≃ₜ C where
  toFun := flat
  invFun := unflat
  left_inv := unflat_flat
  right_inv := flat_unflat
  continuous_toFun := continuous_pi fun n =>
    (continuous_apply (Nat.unpair n).2).comp (continuous_apply (Nat.unpair n).1)
  continuous_invFun := continuous_pi fun i => continuous_pi fun j =>
    continuous_apply (Nat.pair i j)

/-- A recursive test on simultaneous finite prefixes. A path must pass at every
level, so the associated tree takes the conjunction up to the given length. -/
def Projection {X α : Type} [Primcodable α] (read : X → ℕ → α) (S : Set X) : Prop :=
  ∃ T : α × Word → Prop, ComputablePred T ∧
    ∀ x, x ∈ S ↔ ∃ w : Baire, ∀ n, T (read x n, pref w n)

def fieldRead (p : Ω × Baire) (n : ℕ) := (pref (flat p.1) n, pref p.2 n)

def LightfaceDelta11 (P : Set (Ω × Baire)) : Prop :=
  Projection fieldRead P ∧ Projection fieldRead Pᶜ

def LightfaceSet (S : Set Baire) : Prop :=
  Projection pref S ∧ Projection pref Sᶜ

def digitRead (p : ℕ × ℕ) (_ : ℕ) := p

def Hyperarithmetic (y : Baire) : Prop :=
  Projection digitRead {p | y p.1 = p.2} ∧ Projection digitRead {p | y p.1 ≠ p.2}

def body (T : Word × Word → Prop) : Set (Baire × Baire) :=
  {p | ∀ n, T (pref p.1 n,pref p.2 n)}

theorem body_closed (T : Word × Word → Prop) : IsClosed (body T) := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨x,w⟩ h
  change ¬ ∀ n, T (pref x n, pref w n) at h
  obtain ⟨n,hn⟩ := not_forall.mp h
  refine ⟨PiNat.cylinder x n ×ˢ PiNat.cylinder w n, ?_,
    (PiNat.isOpen_cylinder _ _ _).prod (PiNat.isOpen_cylinder _ _ _),
    PiNat.self_mem_cylinder _ _, PiNat.self_mem_cylinder _ _⟩
  rintro ⟨a,b⟩ ⟨ha,hb⟩ hab
  rw [pcyl] at ha hb
  exact hn (by rw [← show pref a n = _ from ha, ← show pref b n = _ from hb]; exact hab n)

/-- Baire in the closed witnessing space gives a finite restriction with
nonempty projection contained in a single compact subset of S. -/
theorem compact_patch {S : Set Baire} (h : Projection pref S)
    (hs : IsSigmaCompact S) (ne : S.Nonempty) :
    ∃ (T : Word × Word → Prop) (u v : Word) (K : Set Baire),
      ComputablePred T ∧ IsCompact K ∧ K ⊆ S ∧
      let A := {x : Baire | ∃ w : Baire, (x,w) ∈ body T ∧
        pref x u.length = u ∧ pref w v.length = v}
      A.Nonempty ∧ A ⊆ K := by
  obtain ⟨T,ht,he⟩ := h
  obtain ⟨K,hK,hcov⟩ := hs
  obtain ⟨x,hx⟩ := ne
  obtain ⟨w,hw⟩ := (he x).mp hx
  let : Nonempty (body T) := ⟨⟨(x,w),hw⟩⟩
  let := (body_closed T).isCompletelyMetrizableSpace
  let U (n : ℕ) := (fun a : body T => a.val.1) ⁻¹' K n
  have mc (n : ℕ) : IsClosed (U n) := (hK n).isClosed.preimage continuous_subtype_val.fst
  have cov : ⋃ i, U i = univ := by
    apply eq_univ_of_forall
    intro a
    have hmem := (he a.val.1).mpr ⟨a.val.2,a.property⟩
    rw [← hcov] at hmem
    obtain ⟨i,hi⟩ := mem_iUnion.mp hmem
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨i,a,ha⟩ := nonempty_interior_of_iUnion_of_closed mc cov
  obtain ⟨V,hV,hv⟩ := isOpen_induced_iff.mp (isOpen_interior (s := U i))
  have H := hV.mem_nhds (show a.val ∈ V from show a ∈ Subtype.val ⁻¹' V by rwa [hv])
  rw [← Prod.mk.eta (p := a.val), nhds_prod_eq] at H
  obtain ⟨R,hr,Q,hq,hsub⟩ := mem_prod_iff.mp H
  obtain ⟨n,hn⟩ := patch hr
  obtain ⟨k,hk⟩ := patch hq
  refine ⟨T,pref a.val.1 n,pref a.val.2 k,K i,ht,hK i,
    hcov ▸ subset_iUnion K i,?_,?_⟩
  · exact ⟨a.val.1,a.val.2,a.property,by simp,by simp⟩
  · rintro y ⟨b,hy,hy₁,hy₂⟩
    have m : (⟨(y,b),hy⟩ : body T) ∈ Subtype.val ⁻¹' V :=
      hsub (show (y,b) ∈ R ×ˢ Q from
        ⟨hn (by rw [pcyl]; simpa using hy₁), hk (by rw [pcyl]; simpa using hy₂)⟩)
    rw [hv] at m
    exact (show (⟨(y,b),hy⟩ : body T) ∈ U i from interior_subset m)

end InvariantsUniversality.TypicalConstantSelection
