import IU1077Tower

set_option autoImplicit false
open scoped Classical
namespace IU1077
noncomputable section
open Set Function Subgroup
variable {G H : Type} [Group G] [Group H]

def conjBy (x g : G) : G := g * x * g⁻¹

/-- Infinite conjugacy classes except at the identity. -/
def icc (G : Type) [Group G] : Prop :=
  ∀ x : G, x ≠ 1 → (range (conjBy x)).Infinite

theorem icc_simple [Infinite G] (hi : icc G) (hq : QuasiFinite G) :
    IsSimpleGroup G := by
  constructor
  intro N hn
  by_cases ht : N = ⊤
  · exact Or.inr ht
  left
  by_contra h
  obtain ⟨⟨x,hx⟩,hne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp h
  apply hi x (fun he => hne (Subtype.ext he))
  apply (finite_coe_iff.mp (hq N ht)).subset
  rintro _ ⟨g,rfl⟩
  exact hn.conj_mem _ hx g

/-- Use actual preimages to choose arbitrarily many different images.
This definition depends only on the current stage. -/
def sample (f : G → H) (j : ℕ) : G :=
  if h : (range f).Infinite then
    (Set.Infinite.natEmbedding (range f) h j).property.choose else 1

omit [Group H] in
theorem sample_inj (f : G → H) (h : (range f).Infinite) :
    Injective (fun j => f (sample f j)) := by
  have he (j : ℕ) : f (sample f j) = (Set.Infinite.natEmbedding (range f) h j).val := by
    rw [sample,dite_eq_left h]
    exact (Set.Infinite.natEmbedding (range f) h j).property.choose_spec
  intro i j e
  simp only [he] at e
  exact (Set.Infinite.natEmbedding (range f) h).injective (Subtype.ext e)

theorem unbounded_range {α β : Type} (f : α → β)
    (h : ∀ n : ℕ, ∃ a : Fin n → α, Injective (f ∘ a)) : (range f).Infinite := by
  intro hf
  have : Finite (range f) := finite_coe_iff.mpr hf
  obtain ⟨a,ha⟩ := h (Nat.card (range f)+1)
  have hc := Nat.card_le_card_of_injective (fun j => (⟨f (a j),a j,rfl⟩ : range f))
    (fun _ _ he => ha (congrArg Subtype.val he))
  rw [Nat.card_fin] at hc
  exact Nat.not_succ_le_self _ hc

namespace Tower
variable (A : Tower G) (e : ℕ → G)

/-- At stage i protect i distinct elements as well as i conjugates of
each of the first i+1 surviving words. -/
def marks (i : ℕ) : Set G :=
  (range fun j : Fin i => sample (A.atStage i) j.val) ∪
  ⋃ k ∈ Iic i, range fun j : Fin i =>
    conjBy (e k) (sample (A.atStage i ∘ conjBy (e k)) j.val)

def tests (B : ℕ → Set G) (i : ℕ) : Set G :=
  ⋃ j ∈ Iic i, B j ∪ A.marks e j

theorem finite_tests {B : ℕ → Set G} (hb : ∀ n, (B n).Finite) (i : ℕ) :
    (A.tests e B i).Finite := by
  apply (finite_Iic i).biUnion
  intro j _
  exact (hb j).union ((finite_range _).union
    ((finite_Iic j).biUnion fun _ _ => finite_range _))

theorem mono_tests (B : ℕ → Set G) : Monotone (A.tests e B) := by
  intro i j hij x hx
  obtain ⟨k,hk,h⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨k,le_trans hk hij,h⟩

variable {B : ℕ → Set G}

def Protected (B : ℕ → Set G) :=
  ∀ i, InjOn (A.push (Nat.le_succ i)) (A.atStage i '' A.tests e B i)

theorem marks_kept (h : A.Protected e B) (i : ℕ) :
    InjOn (A.finish i) (A.atStage i '' A.marks e i) := by
  apply (A.keep (A.mono_tests e B) h i).mono
  exact image_mono fun _ hx => mem_iUnion₂.mpr ⟨i,mem_Iic.mpr le_rfl,Or.inr hx⟩

theorem limit_infinite (h : A.Protected e B) (hs : ∀ i, Infinite (A.Stage i)) :
    Infinite A.Limit := by
  have he : (range A.toLimit).Infinite := by
    apply unbounded_range
    intro n
    have := hs n
    have hf : (range (A.atStage n)).Infinite := by
      rw [(QuotientGroup.mk'_surjective (A.N n)).range_eq]
      exact infinite_univ
    let a := fun j : Fin n => sample (A.atStage n) j.val
    have hm (j : Fin n) : A.atStage n (a j) ∈ A.atStage n '' A.marks e n :=
      ⟨_,Or.inl ⟨j,rfl⟩,rfl⟩
    exact ⟨a,fun i j hij => Fin.ext (sample_inj _ hf
      (A.marks_kept e h n (hm i) (hm j) hij))⟩
  have := he.to_subtype
  exact Infinite.of_injective (Subtype.val : range A.toLimit → _) Subtype.val_injective

theorem limit_icc (h : A.Protected e B) (hs : ∀ i, icc (A.Stage i))
    (he : Surjective e) : icc A.Limit := by
  intro x hx
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective A.total x
  obtain ⟨k,rfl⟩ := he u
  apply unbounded_range
  intro n
  let m := max k n
  let f := A.atStage m ∘ conjBy (e k)
  have hf : (range f).Infinite := by
    have hne : A.atStage m (e k) ≠ 1 := by
      intro hh
      exact hx ((congrArg (A.finish m) hh).trans (map_one _))
    apply (hs m _ hne).mono
    rintro _ ⟨g,rfl⟩
    obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective (A.N m) g
    exact ⟨v,by simp [f,conjBy,atStage]⟩
  let a (j : Fin n) := sample f j.val
  have hm (j : Fin n) : f (a j) ∈ A.atStage m '' A.marks e m := by
    refine ⟨_,Or.inr (mem_iUnion₂.mpr ⟨k,mem_Iic.mpr (le_max_left k n),?_⟩),rfl⟩
    exact ⟨⟨j.val,lt_of_lt_of_le j.isLt (le_max_right k n)⟩,rfl⟩
  refine ⟨fun j => A.toLimit (a j),?_⟩
  intro i j hij
  apply Fin.ext
  apply sample_inj f hf
  apply A.marks_kept e h m (hm i) (hm j)
  change A.toLimit (conjBy (e k) (a i)) = A.toLimit (conjBy (e k) (a j))
  simpa [comp_def,conjBy,toLimit] using hij

end Tower
end
end IU1077
