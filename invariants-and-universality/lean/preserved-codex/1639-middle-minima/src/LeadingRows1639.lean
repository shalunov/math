import Pivot1639

/-! Disjoint choices for each leading coordinate and termination of
primitive reduction by well-founded induction on the ordinal slots. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632
namespace IU1639.NamedGroup.Middle
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B] {p q r : B}

variable {A : B → AddSubgroup (SmallDivisible κ)}
  {S T : Set (B × SmallDivisible κ)} {x y : SmallDivisible κ} {n : ℕ} {i : Slot κ}

structure Rows (A : B → AddSubgroup (SmallDivisible κ)) (n : ℕ)
    (T : Set (B × SmallDivisible κ)) : Prop where
  exists_pivot : ∀ z ∈ T, ∃ i, Pivot A n i z
  apart : ∀ a ∈ T, ∀ b ∈ T, ∀ i, Pivot A n i a → Pivot A n i b → ⊥ < a.1 ⊓ b.1 → a = b

theorem max_rows (A : B → AddSubgroup (SmallDivisible κ)) (n : ℕ) :
    ∃ T, Maximal (Rows A n) T := by
  apply zorn_subset {T | Rows A n T}
  intro c hc h
  have get {U} (hu : U ∈ c) : Rows A n U := hc hu
  refine ⟨⋃₀ c,⟨?_,?_⟩,fun _ ht => Set.subset_sUnion_of_mem ht⟩
  · rintro z ⟨U,hu,hz⟩
    exact (get hu).exists_pivot z hz
  rintro a ⟨U,hu,ha⟩ b ⟨W,hw,hb⟩
  rcases h.total hu hw with e|e
  · exact (get hw).apart _ (e ha) _ hb
  exact (get hu).apart _ ha _ (e hb)

theorem row_below (h : Maximal (Rows A n) T) (hz : Pivot A n i (p,x)) :
    ∃ z ∈ T, Pivot A n i z ∧ ⊥ < p ⊓ z.1 := by
  by_contra he
  have hold (a) (ha : a ∈ T) (j) (h₁ : Pivot A n j (p,x)) (h₂ : Pivot A n j a)
      (hpos : ⊥ < p ⊓ a.1) : False :=
    he ⟨a,ha,(h₁.unique hz) ▸ h₂,hpos⟩
  have add : Rows A n (insert (p,x) T) := by
    constructor
    · rintro a (rfl|ha)
      · exact ⟨i,hz⟩
      exact h.1.exists_pivot a ha
    rintro a (rfl|ha) b (rfl|hb) j ha' hb' hn
    · rfl
    · exact (hold _ hb _ ha' hb' hn).elim
    · exact (hold _ ha _ hb' ha' (by rw [inf_comm];exact hn)).elim
    exact h.1.apart _ ha _ hb j ha' hb' hn
  have hm : (p,x) ∈ T := h.2 add (Set.subset_insert _ _) (Set.mem_insert _ _)
  exact he ⟨_,hm,hz,by rw [inf_idem];exact hz.1⟩

def torsion (A : B → AddSubgroup (SmallDivisible κ)) (n : ℕ) (p : B) :=
  A p ⊓ killedBy (SmallDivisible κ) n

theorem basis_covers (ha : Antitone A) (h : Maximal (Rows A n) T)
    (ht : Total (torsion A n) S) : Total (level A n) (S ∪ T) := by
  classical
  let Reach (p : B) (x : SmallDivisible κ) := ∃ q, ⊥ < q ∧ q ≤ p ∧ x ∈ span (S ∪ T) q
  have base {p} {x : SmallDivisible κ} (hp : ⊥ < p) (hx : x ∈ level A n p)
      (he : n • x = 0) : Reach p x := by
    obtain ⟨q,hq,hqp,hx'⟩ := ht _ hp x ⟨(level_mem.mp hx).1,mem_killedBy.mpr he⟩
    exact ⟨_,hq,hqp,move Set.subset_union_left le_rfl hx'⟩
  have main (i : Slot κ) : ∀ p, ⊥ < p → ∀ x ∈ level A n p, before n i x → Reach p x := by
    refine (wellFounded_lt (α := Slot κ)).induction (C := fun j => ∀ p, ⊥ < p → ∀ x ∈ level A n p, before n j x → Reach p x) i ?_
    · intro i ih p hp x hx hb
      have prior {p} (hp : ⊥ < p) (y : SmallDivisible κ) (hy : y ∈ level A n p)
          (hv : ∀ j, i ≤ j → (n • y) j = 0) : Reach p y := by
        by_cases he : n • y = 0
        · exact base hp hy he
        let t := (n • y).support
        have hne : t.Nonempty := Finsupp.support_nonempty_iff.mpr he
        have hi : t.max' hne < i := lt_of_not_ge (fun hh =>
          (Finsupp.mem_support_iff.mp (t.max'_mem hne)) (hv _ hh))
        exact ih _ hi p hp y hy (fun j hj => by
          by_contra hne'
          exact hj.not_ge (t.le_max' _ (Finsupp.mem_support_iff.mpr hne')))
      by_cases he : (n • x) i = 0
      · exact prior hp x hx (fun j hj => hj.eq_or_lt.elim (fun e => e ▸ he) (hb j))
      obtain ⟨⟨b,w⟩,hv,hbp⟩ := pivot_exists hp hx hb he
      obtain ⟨⟨c,y⟩,hc,hy,ho⟩ := row_below h hv
      have hu : b ⊓ c ≤ p := inf_le_left.trans hbp
      obtain ⟨z,hz,hl⟩ := hy.divide ha ho inf_le_right (level_anti ha n hu hx) hb
      obtain ⟨q,hq,hqs,hh⟩ := prior ho _ hz hl
      have hmem : y ∈ span (S ∪ T) q := basic (Or.inr hc) (hqs.trans inf_le_right)
      refine ⟨q,hq,hqs.trans hu,?_⟩
      simpa only [sub_add_cancel] using (span (S ∪ T) q).add_mem hh
        ((span _ _).zsmul_mem hmem z)
  intro p hp x hx
  by_cases he : n • x = 0
  · exact base hp hx he
  let t := (n • x).support
  have hne : t.Nonempty := Finsupp.support_nonempty_iff.mpr he
  exact main (t.max' hne) p hp x hx (fun j hj => by
    by_contra hv
    exact hj.not_ge (t.le_max' _ (Finsupp.mem_support_iff.mpr hv)))

end IU1639.NamedGroup.Middle
