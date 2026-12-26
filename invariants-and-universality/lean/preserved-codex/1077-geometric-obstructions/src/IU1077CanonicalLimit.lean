import IU1077StageWords
set_option autoImplicit false
open scoped Classical
namespace IU1077.Graded.Parameters
noncomputable section
open Presentation Graded Set Function Subgroup
variable (P : Parameters)

abbrev Label := {e : Key // ∃ k, e ∈ P.catalog k}
def relator (i : P.Label) := P.relation i.val
def rank (i : P.Label) := i.val.1.length
abbrev GroupAtInfinity := J P.relator
abbrev limitMap : F₂ →* P.GroupAtInfinity := π P.relator

theorem occurs (i : P.Label) :
    ∃ j, P.rank i = j+1 ∧ i.val ∈ P.newAt (P.catalog j) (j+1) := by
  obtain ⟨k,hk⟩ := i.property
  exact P.first_rank hk

theorem catalog_iff (i : P.Label) (k : ℕ) :
    i.val ∈ P.catalog k ↔ P.rank i ≤ k := by
  refine ⟨fun h => P.prefix_bound h,?_⟩
  obtain ⟨j,e,hj⟩ := P.occurs i
  rw [e]
  intro h
  apply P.ascending h
  rw [catalog]
  exact Or.inr hj

theorem finite_labels (k : ℕ) : {i : P.Label | P.rank i ≤ k}.Finite := by
  have h := (P.prefix_finite k).preimage
    (show InjOn (Subtype.val : P.Label → _) _ from Subtype.val_injective.injOn)
  exact h.subset (fun i hi => (P.catalog_iff i k).mpr hi)

theorem counted : Countable P.Label :=
  countable_indices P.rank (fun n => (P.finite_labels n).countable)

theorem stage_closure (k : ℕ) :
    P.kernel (P.catalog k) = through P.relator P.rank k := by
  unfold kernel through
  congr 1
  ext g
  constructor
  · rintro ⟨e,h,rfl⟩
    exact ⟨⟨e,k,h⟩,P.prefix_bound h,rfl⟩
  rintro ⟨i,h,rfl⟩
  exact ⟨i.val,(P.catalog_iff i k).mpr h,rfl⟩

theorem before (k : ℕ) :
    P.kernel (P.catalog k) = below P.relator P.rank (k+1) := by
  rw [stage_closure]
  simp only [through,below,Nat.lt_succ_iff]

theorem into_limit (k : ℕ) : P.kernel (P.catalog k) ≤ N P.relator := by
  rw [stage_closure]
  exact normalClosure_mono (image_subset_range _ _)

def send (k : ℕ) : P.G k →* P.GroupAtInfinity :=
  QuotientGroup.map _ _ (MonoidHom.id _) (P.into_limit k)
@[simp] theorem factor (k : ℕ) (g : F₂) : P.send k (P.q k g) = P.limitMap g := rfl
@[simp] theorem value_factor (k : ℕ) (w : Word) :
    P.send k (value (P.q k) w) = value P.limitMap w := rfl

theorem send_onto (k : ℕ) : Surjective (P.send k) := by
  intro a
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (N P.relator) a
  exact ⟨P.q k g,rfl⟩

theorem kill {k : ℕ} {e : Key} (he : e ∈ P.newAt (P.catalog k) (k+1)) :
    P.limitMap (P.relation e) = 1 := by
  have h : e ∈ P.catalog (k+1) := by rw [catalog]; exact Or.inr he
  exact (QuotientGroup.eq_one_iff _).mpr
    (P.into_limit (k+1) (subset_normalClosure ⟨_,h,rfl⟩))

theorem kill_period {k : ℕ} {A : Word} (ha : A ∈ periods (P.q k) (k+1)) :
    value P.limitMap A ^ P.p.val = 1 := by
  have h := P.kill (k := k) (e := (A,none)) ⟨ha,trivial⟩
  rwa [first_word,map_pow] at h

theorem kernel_union (g : F₂) :
    g ∈ N P.relator ↔ ∃ k, g ∈ P.kernel (P.catalog k) := by
  refine ⟨?_,fun ⟨k,h⟩ => P.into_limit k h⟩
  rw [← fill_eq]
  rintro ⟨d,rfl⟩
  obtain ⟨m,hm⟩ := (List.finite_toSet (d.map fun c => P.rank c.idx)).exists_le
  refine ⟨m,?_⟩
  have hr (c : Cell P.Label) (hc : c ∈ d) : c.word P.relator ∈ P.kernel (P.catalog m) := by
    have hle : P.rank c.idx ≤ m := hm _ (List.mem_map.mpr ⟨c,hc,rfl⟩)
    have hu : P.relator c.idx ∈ P.kernel (P.catalog m) :=
      subset_normalClosure ⟨_,(P.catalog_iff c.idx m).mpr hle,rfl⟩
    apply (P.normal _).conj_mem
    split
    · exact hu
    exact inv_mem hu
  apply list_prod_mem
  intro a ha
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
  exact hr c hc

end
end IU1077.Graded.Parameters
