import IU211Actions

/-! Finite capture for every actual value, including values represented at different indices. -/
open Set Function Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Topology Classical
noncomputable section
namespace InvariantsUniversality.RowCore
open InvariantsUniversality.RowPermutation

variable {κ : Type*} {part : ℕ → κ} {L : Filter Ω} {A : Family}

def Hits (L : Filter Ω) (A : Family) :=
  ∀ f : Ω → C, Measurable f → (∀ᶠ x in L, f x ∈ padded A x) →
    ∀ᶠ x in L, ∃ F : Window, ∃ᶠ y in L, f (mix F x y) = f x

lemma capture_from [CountableInterFilter L] (t : Theory L) (a : Listed L A)
    (z : ∀ F : Window, Zero L A F) (h : Hits L A) : Capture L A := by
  obtain ⟨k,m,e⟩ := a.enum
  have mem (n) : ∀ᶠ x in L, k n x ∈ padded A x :=
    e.mono fun x hx => hx ▸ (show k n x ∈ range (fun j => k j x) from ⟨n,rfl⟩)
  have all : ∀ᶠ x in L, ∀ n, ∃ F : Window, ∃ᶠ y in L, k n (mix F x y) = k n x :=
    eventually_countable_forall.mpr fun n => h _ (m n) (mem n)
  have rows : ∀ᶠ x in L, ∀ F : Window, ∀ v, (∃ᶠ y in L, v ∈ A (mix F x y)) →
      v ∈ sectionList L A F x := eventually_countable_forall.mpr z
  have ee : ∀ᶠ x in L, ∀ F : Window, ∀ᶠ y in L,
      range (fun n => k n (mix F x y)) = padded A (mix F x y) :=
    eventually_countable_forall.mpr fun F => t.push F e
  filter_upwards [e,all,rows,ee] with x hx ha hz he v hv
  have q := tag_mem.mpr hv
  rw [← hx] at q
  obtain ⟨n,hn⟩ := q
  obtain ⟨F,hf⟩ := ha n
  refine ⟨F,hz F v ((hf.and_eventually (he F)).mono fun y hy => tag_mem.mp ?_)⟩
  rw [← hy.2]
  exact ⟨n,hy.1.trans hn⟩

lemma orbit_bank {f : Ω → C} {k : Bank} {g : Ω → Ω}
    (e : ∀ᵐ x ∂μ, range (fun n => k n x) = padded A x)
    (h : ∀ᵐ x ∂μ, f x ∈ padded A x)
    (mp : MeasurePreserving g μ μ) (inv : ∀ x, A (g x) = A x) :
    ∀ᵐ x ∂μ, ∃ n, k n x = f (g x) := by
  filter_upwards [e,mp.quasiMeasurePreserving.ae h] with x hx hy
  change f (g x) ∈ range (fun n => k n x)
  rw [hx]
  simpa only [padded,inv] using hy

theorem prob_bit_capture (a : Listed (ae μ) A) (i : BitChanges A) : Capture (ae μ) A := by
  refine capture_from prob_theory a (fun F => prob_bit_zero a i F) ?_
  intro f m h
  obtain ⟨k,mk,e⟩ := a.enum
  apply prob_hits m
  intro ε he
  obtain ⟨F,s⟩ := flip_small f m k mk (fun g => orbit_bank e h (flip_mp g) (i.inv g)) ε he
  exact ⟨F,flip_collision m s⟩

theorem prob_part_capture (inf : ∀ i, {j | part j = part i}.Infinite)
    (a : Listed (ae μ) A) (i : ByParts part A) : Capture (ae μ) A := by
  refine capture_from prob_theory a (fun F => prob_part_zero inf a i F.finite_toSet) ?_
  intro f m h
  obtain ⟨k,mk,e⟩ := a.enum
  apply prob_hits m
  intro ε he
  obtain ⟨F,s⟩ := perm_small part f m k mk
    (fun σ w => orbit_bank e h (perm_mp σ) (i σ w)) ε he
  exact ⟨F,perm_collision inf m s⟩

lemma Listed.pad_count (a : Listed L A) (x : Ω) : (padded A x).Countable :=
  ((a.count x).image tag).insert missing

theorem cat_bit_capture (a : Listed (residual Ω) A) (i : BitChanges A) :
    Capture (residual Ω) A := by
  have := res_ne
  refine capture_from cat_theory a (fun F => cat_bit_zero a i F) ?_
  intro f m h
  have q := cat_flip_capture m a.pad_count (fun g x => by simp only [padded,i.inv]) h
  exact q.mono fun _ hx => hx.imp fun _ hy => hy.frequently

theorem cat_part_capture (inf : ∀ i, {j | part j = part i}.Infinite)
    (a : Listed (residual Ω) A) (i : ByParts part A) : Capture (residual Ω) A := by
  have := res_ne
  refine capture_from cat_theory a (fun F => cat_part_zero inf a i F.finite_toSet) ?_
  intro f m h
  have q := cat_perm_capture inf m a.pad_count
    (fun σ w x => by simp only [padded,i σ w]) h
  exact q.mono fun _ hx => hx.imp fun _ hy => hy.frequently

end InvariantsUniversality.RowCore
