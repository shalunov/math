import IntegralPure1636

/-! Local cyclic generators for a bounded group. The index remains
small because each new element is read on a smaller piece by a label.
The order is carried along with the label. -/
noncomputable section
namespace IU.Model1636.Integral
open IU1632 Set
open scoped Classical
variable {A M J : Type} [CompleteBooleanAlgebra A] [AddCommGroup M] {p q : A}
  {x y : M} {u v : Word J} {s : Permits A J} {R : Action A M} {g : J → M} {d : J → ℕ}

theorem chain_finite {c : Set (Permits A J)} (hc : c.Nonempty)
    (hd : DirectedOn (· ⊆ ·) c) (t : Finset J)
    (ha : ∀ i ∈ t, ∃ r, (i,r) ∈ ⋃₀ c ∧ p ≤ r) :
    ∃ s ∈ c, ∀ i ∈ t, ∃ r, (i,r) ∈ s ∧ p ≤ r := by
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨s,hs⟩ := hc
    exact ⟨s,hs,by simp⟩
  | @insert i t _ ih =>
    obtain ⟨s,hs,h⟩ := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    obtain ⟨r,⟨b,hb,hr⟩,hp⟩ := ha i (Finset.mem_insert_self _ _)
    obtain ⟨z,hz,h₁,h₂⟩ := hd s hs b hb
    refine ⟨z,hz,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨r,h₂ hr,hp⟩
    obtain ⟨a,hj,ha⟩ := h j hj
    exact ⟨a,h₁ hj,ha⟩

theorem maximal (R : Action A M) (g : J → M) (d : J → ℕ) :
    ∃ s, Pure R g d s ∧ ∀ t, Pure R g d t → s ⊆ t → t ⊆ s := by
  have chain (c : Set (Permits A J)) (hc : c ⊆ {s | Pure R g d s})
      (h : IsChain (· ⊆ ·) c) : Pure R g d (⋃₀ c) := by
    constructor
    · rintro i r ⟨s,hs,hi⟩
      exact (show Pure R g d s from hc hs).killed i r hi
    intro q hq u hu t x he i
    by_cases hi : i ∈ u.support
    · obtain ⟨_,⟨s,hs,_⟩,_⟩ := hu i hi
      obtain ⟨v,hv,hv'⟩ := chain_finite ⟨s,hs⟩ h.directedOn u.support hu
      exact (show Pure R g d v from hc hv).division q hq u hv' t x he i
    · exact ⟨0,by simp [Finsupp.notMem_support_iff.mp hi]⟩
  obtain ⟨s,hs,hmax⟩ := zorn_subset {s | Pure R g d s} (fun c hc h =>
    ⟨⋃₀ c,chain c hc h,fun _ hs => subset_sUnion_of_mem hs⟩)
  exact ⟨s,hs,fun _ ht h => hmax ht h⟩

theorem complete_bounded (h : Pure R g d s) (hm : ∀ t, Pure R g d t → s ⊆ t → t ⊆ s)
    {n : ℕ} (hn : 0 < n) (hk : ∀ x : M, n • x = 0)
    (loc : ∀ (p : A), ⊥ < p → ∀ x : M, ∀ k : ℕ,
      ∃ q : A, ⊥ < q ∧ q ≤ p ∧ ∃ i, d i = k ∧ R.cut q (g i) = R.cut q x)
    (x : M) : R.seen g s x = ⊤ := by
  by_contra hex
  obtain ⟨U,k,a,hk',ha,he⟩ := R.maximum g hn hk hex
  obtain ⟨p,hp,hseen,ho⟩ := R.open_piece g hk' ha he
  obtain ⟨q,hq,hqp,u,hu,hu'⟩ := R.read g hp hseen
  have eq : R.cut q (eval g u) = (k : ℤ) • R.cut q a := by simpa using hu'.symm
  obtain ⟨y,hy,hz⟩ := h.lift hq hu _ _ eq
  obtain ⟨r,hr,hrq,i,rfl,hi⟩ := loc q hq (a-y) k
  have hk0 : (d i : ℤ) • R.cut r (g i) = 0 := by
    rw [hi,← R.down hrq,← map_zsmul,map_sub,smul_sub,hy,eq,sub_self,map_zero]
  have order (W : Ultra A) (hw : W.holds r) : addOrderOf (R.proj g s W (g i)) = d i ∧
      ∀ z : R.fiber g s W, d i • z = 0 := by
    rw [R.proj_eq g s W hw hi,map_sub,hz W (W.up hrq hw),sub_zero]
    exact ho W (W.up (hrq.trans hqp) hw)
  have hi' : (i,r) ∈ s := hm _ (h.extend hk' hk0 order) (subset_insert _ _) (mem_insert _ _)
  obtain ⟨W,hw⟩ := Ultra.through hr
  have hz' := R.proj_word g W hw (active.single hi' 1)
  rw [eval_one,one_smul] at hz'
  have ht := (order W hw).1
  rw [hz',addOrderOf_zero] at ht
  exact hk'.ne ht

end IU.Model1636.Integral
