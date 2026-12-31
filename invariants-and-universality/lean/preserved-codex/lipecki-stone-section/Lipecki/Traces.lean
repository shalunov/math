import Lipecki.Algebras

open Set Filter Topology
noncomputable section
namespace Lipecki
open MeasureTheory TopologicalSpace

theorem range_index (b : Bool) : range (index b) = piece b := by
  ext n
  constructor
  · rintro ⟨m,rfl⟩
    exact tag_index b m
  intro h
  change tag n = b at h
  subst b
  rcases Nat.even_or_odd n with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [← two_mul, even_tag]
    exact ⟨k,rfl⟩
  rw [odd_tag]
  exact ⟨k,rfl⟩

theorem in_piece {A : Set ℕ} {b : Bool} (h : index b ⁻¹' A ∈ small) :
    A ∩ piece b ∈ large := by
  rcases h with h|h
  · rw [← range_index,←image_preimage_eq_inter_range]
    exact inclusion (.inl (h.image _))
  have w : Aᶜ ∩ piece b ∈ large := by
    rw [← range_index,←image_preimage_eq_inter_range]
    exact inclusion (.inl (h.image _))
  have e : A ∩ piece b = piece b \ (Aᶜ ∩ piece b) := by
    ext n
    simp only [mem_inter_iff,Set.mem_sdiff,mem_compl_iff]
    tauto
  exact e.symm ▸ large_algebra.sdiff_mem (piece_large b) w

theorem parity_to_large {A : Set ℕ} (h : ∀ b, index b ⁻¹' A ∈ small) :
    A ∈ large := by
  have e : (A ∩ piece true) ∪ (A ∩ piece false) = A := by
    ext n
    simp only [mem_union,mem_inter_iff,piece,mem_ofPred_eq]
    cases tag n <;> simp
  rw [←e]
  exact large_algebra.union_mem (in_piece (h true)) (in_piece (h false))

theorem trace_parity {A : Set ℕ} (v : A ∈ traces atom) :
    ∀ b, index b ⁻¹' A ∈ small := by
  obtain ⟨U,h,rfl⟩ := v
  intro b
  exact (small_iff _).mpr ⟨endPt b ∈ U,eventual_clopen h (atom_subseq b)⟩

theorem trace_S : traces atom = large := by
  exact Set.Subset.antisymm (fun _ v => parity_to_large (trace_parity v)) large_subset

theorem large_iff (A : Set ℕ) :
    A ∈ large ↔ ∀ b, ∃ P : Prop, ∀ᶠ n in atTop, index b n ∈ A ↔ P := by
  exact ⟨fun v b => (small_iff _).mp (trace_parity (large_subset v) b),
    fun h => parity_to_large (fun b => (small_iff _).mpr (h b))⟩

theorem proper : evens ∉ small := by
  intro h
  obtain ⟨P,v⟩ := (small_iff evens).mp h
  obtain ⟨n,a,b⟩ := ((index_limit true).eventually v |>.and
    ((index_limit false).eventually v)).exists
  simp only [←piece_even,piece,mem_ofPred_eq,tag_index] at a b
  exact Bool.false_ne_true (b.mpr (a.mp trivial))

theorem trace_reflect {Z : Type*} [TopologicalSpace Z] {a : ℕ → Z}
    (h : ∀ z, ∃ f : ℕ → ℕ, Tendsto (fun i => a (f i)) atTop (𝓝 z))
    {U V : Clopens Z} (d : a ⁻¹' (U : Set Z) ⊆ a ⁻¹' (V : Set Z)) : U ≤ V := by
  intro z u
  obtain ⟨f,l⟩ := h z
  obtain ⟨n,g,k⟩ := ((eventual_clopen U.isClopen l).and (eventual_clopen V.isClopen l)).exists
  exact k.mp (d (show f n ∈ a ⁻¹' (U : Set Z) from g.mpr u))

def traceIso {Z : Type*} [TopologicalSpace Z] {a : ℕ → Z}
    (h : ∀ z, ∃ f : ℕ → ℕ, Tendsto (fun i => a (f i)) atTop (𝓝 z))
    {A : Set (Set ℕ)} (e : traces a = A) : Clopens Z ≃o ↥A := by
  let f := fun U : Clopens Z => (⟨a ⁻¹' (U : Set Z),by rw [← e]; exact ⟨_,U.isClopen,rfl⟩⟩ : ↥A)
  have iff (U V : Clopens Z) : f U ≤ f V ↔ U ≤ V :=
    ⟨trace_reflect h,fun l => preimage_mono l⟩
  have j : Function.Injective f := fun U V l => le_antisymm
    ((iff U V).mp l.le) ((iff V U).mp l.ge)
  have s : Function.Surjective f := by
    rintro ⟨u,v⟩
    rw [←e] at v
    obtain ⟨U,d,rfl⟩ := v
    exact ⟨⟨U,d⟩,rfl⟩
  exact ⟨Equiv.ofBijective f ⟨j,s⟩,by intro U V; exact iff U V⟩

def stone_X : Clopens X ≃o ↥small := traceIso (a:=point) (by
  intro x
  rcases classify x with rfl|⟨n,rfl⟩
  · exact ⟨id,point_limit⟩
  exact ⟨fun _ => n,tendsto_const_nhds⟩) trace_X

def stone_S : Clopens S ≃o ↥large := traceIso (a:=atom) (by
  intro z
  rcases classifyS z with h|⟨n,rfl⟩
  · rw [h]
    exact ⟨_,atom_subseq _⟩
  exact ⟨fun _ => n,tendsto_const_nhds⟩) trace_S

def pull (U : Clopens X) : Clopens S := ⟨p ⁻¹' (U : Set X),U.isClopen.preimage p.continuous⟩

theorem inclusion_stone (U : Clopens X) :
    stone_S (pull U) = (⟨(stone_X U).1,inclusion (stone_X U).2⟩ : ↥large) := rfl

end Lipecki
