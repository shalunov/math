module
public import JointGroupsOneIntervalExact

@[expose] public section
open scoped Cardinal Classical
open Cardinal
universe u
namespace IU.Root.Ch17.JointGroups.Boundary
noncomputable section

/- Theorem 15.6.1, p. 299. Each coordinate is a genuine maximal convex
   zero run below k. No choice of a distinguished point in the run is data. -/
variable {X : Type u} [LinearOrder X]

def Together (f : X → X → Bool) (k i j : X) : Prop :=
  ∀ t, (i ≤ t ∧ t ≤ j) ∨ (j ≤ t ∧ t ≤ i) → t < k ∧ f t k = false

variable {f : X → X → Bool} {i j k l : X}

theorem Together.symm (h : Together f k i j) : Together f k j i :=
  fun t ht => h t ht.symm

theorem Together.trans (h : Together f k i j) (h' : Together f k j l) :
    Together f k i l := by
  intro t ht
  rcases ht with ⟨hit,htl⟩ | ⟨hlt,hti⟩ <;> rcases le_total t j with htj | hjt
  · exact h _ (.inl ⟨hit,htj⟩)
  · exact h' _ (.inl ⟨hjt,htl⟩)
  · exact h' _ (.inr ⟨hlt,htj⟩)
  · exact h _ (.inr ⟨hjt,hti⟩)

structure Run (f : X → X → Bool) where
  top : X
  block : Set X
  inhabited : block.Nonempty
  maximal : ∀ i ∈ block, ∀ j, j ∈ block ↔ Together f top i j

def Run.A (r : Run f) (β : X) : Prop := ∃ i ∈ r.block, i < β ∧ f i β = false
def Run.C (r : Run f) (β : X) : Prop := ∃ j ∈ r.block, β < j ∧ f β j = true
def Run.W (r : Run f) (β : X) : Prop := β < r.top ∧ f β r.top = true

theorem run_tasks (r : Run f) (β : X) : ¬(r.A β ∧ r.C β ∧ r.W β) := by
  rintro ⟨⟨i,hi,hiβ,_⟩,⟨j,hj,hβj,_⟩,_,hf⟩
  have h := (r.maximal i hi j).mp hj β (.inl ⟨hiβ.le,hβj.le⟩)
  exact Bool.false_ne_true (h.2.symm.trans hf)

theorem designated_together (hij : i < j) (hjk : j < k)
    (hz : ∀ t ∈ Set.Icc i j, f t k = false) : Together f k i j := by
  intro t ht
  rcases ht with h | h
  · exact ⟨lt_of_le_of_lt h.2 hjk,hz t h⟩
  · exact (hij.not_ge (h.1.trans h.2)).elim

theorem run_same (r : Run f) {i j k : X} (hij : i < j) (hjk : j < k)
    (hz : ∀ t ∈ Set.Icc i j, f t k = false) (ht : r.top = k) :
    i ∈ r.block ↔ j ∈ r.block := by
  subst k
  have h := designated_together hij hjk hz
  exact ⟨fun hi => (r.maximal i hi j).mpr h,fun hj => (r.maximal j hj i).mpr h.symm⟩

theorem run_common (hij : i < j) (hjk : j < k) (hz : ∀ t ∈ Set.Icc i j, f t k = false) :
    ∃ r : Run f, r.top = k ∧ i ∈ r.block ∧ j ∈ r.block := by
  have h := designated_together hij hjk hz
  let r : Run f := ⟨k,{x | Together f k i x},⟨j,h⟩,fun _ hx _ =>
    ⟨fun hy => Together.trans (Together.symm hx) hy,fun hxy => Together.trans hx hxy⟩⟩
  exact ⟨r,rfl,h.trans h.symm,h⟩

def tupleEntries {J G : Type u} {n : ℕ} (a : J → Fin n → G) :=
  Set.range (fun p : J × Fin n => a p.1 p.2)

theorem tupleEntries_card {G : Type u} {c : Cardinal.{u}} {n : ℕ}
    (hc : ℵ₀ ≤ c) (a : IntervalOrdinal c → Fin n → G) : Cardinal.mk (tupleEntries a) ≤ c := by
  refine Cardinal.mk_range_le.trans ?_
  rw [Cardinal.mk_prod,Cardinal.lift_uzero,Cardinal.mk_ord_toType,
    Cardinal.mk_fin,Cardinal.lift_natCast]
  exact (mul_le_mul' le_rfl ((Cardinal.natCast_le_aleph0 (n:=n)).trans hc)).trans_eq
    (Cardinal.mul_eq_self hc)

/-- Apply the public interval lemma to the hosts after transporting the
    algebraic tuples. No new proof of Lemma 15.6.2 is needed. -/
theorem lower_from_patterns {c d : Cardinal.{u}} (hc : c.IsRegular) (huc : ℵ₀ < c)
    (hd : ℵ₀ ≤ d) (hdc : d < c) (hlarge : c < 2 ^ d) (L : IntervalLadderSystem c d)
    {I : Type u} (Y : I → Type u) (Φ : ∀ i, Bool → Y i → Y i → Prop)
    (Ψ : ∀ i, Y i → Y i → Y i → Prop) (hHost : ∀ i, Cardinal.mk (Y i) ≤ c)
    (hex : ∀ i, IntervalExclusion (Φ i) (Ψ i))
    (hall : ∀ f : IntervalOrdinal c → IntervalOrdinal c → Bool, ∃ i,
      ∃ a : IntervalOrdinal c → Y i, IntervalRealizes (Φ i) (Ψ i) f a) :
    2 ^ d ≤ Cardinal.mk I := by
  have h := one_interval hc huc hd hdc hlarge L Y Y Φ Ψ Φ Ψ Eq Set.univ
    (fun i _ => hHost i) (fun i _ => hex i) hall
    (fun _ _ h => by subst_vars; exact ⟨id,fun _ _ _ e => e,fun _ _ _ e => e⟩)
    (fun i => ⟨i,Set.mem_univ i,rfl⟩)
  simpa using h

#print axioms run_tasks
#print axioms run_common
#print axioms run_same
#print axioms lower_from_patterns
end
end IU.Root.Ch17.JointGroups.Boundary
