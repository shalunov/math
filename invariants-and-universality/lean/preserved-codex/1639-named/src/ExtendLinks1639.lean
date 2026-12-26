import LocalOrder1639

/-! One extension of a partial Boolean embedding. Support is local.
A coordinate can be used only where the corresponding label has already
been represented. This gives a fresh coordinate at every missing label. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
namespace IU1639.NamedGroup.Abelian
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]
    {K : Fiber κ B} {p q r : B} {i : Slot κ}
variable {R S : Links K} {x y : K.Point} {a b : SmallDivisible κ}

def adjoin (R : Links K) (q : B) (x : K.Point) (a : SmallDivisible κ) : Links K :=
  {z | ∃ n : ℤ, (n = 0 ∨ z.1 ≤ q) ∧ (z.1,z.2.1*x^n,z.2.2+n • a) ∈ R}

theorem larger (R : Links K) (q : B) (x : K.Point) (a : SmallDivisible κ) :
    R ⊆ adjoin R q x a := by
  rintro ⟨s,y,b⟩ hb
  refine ⟨0,Or.inl rfl,?_⟩
  simpa only [zpow_zero,mul_one,zero_smul,add_zero] using hb

theorem Good.new_link (h : Good R) (x : K.Point) (a : SmallDivisible κ)
    (hr : r ≤ q) : (r,x,a) ∈ adjoin R q x a := by
  refine ⟨-1,Or.inr hr,?_⟩
  simpa only [zpow_neg,zpow_one,mul_inv_cancel,neg_smul,one_smul,add_neg_cancel]
    using h.unit r

theorem extend (h : Good R) (comm : ∀ x y : K.Point, x * y = y * x)
    (hp : ⊥ < p) (hx : p ≤ x.val i) (hi : Fresh R p i) :
    ∃ S : Links K, Good S ∧ R ⊆ S ∧ ∃ q, ⊥ < q ∧ q ≤ p ∧ ∃ a, (q,x,a) ∈ S := by
  obtain ⟨q,a,hq,hqp,ha,hd⟩ := choose_image h x hp hi
  let S := adjoin R q x a
  have inc : R ⊆ S := larger _ _ _ _
  have used : Used S q i :=
    fun r hr hrq => ⟨r,hr,le_rfl,x,hrq.trans (hqp.trans hx),a,h.new_link x a hrq⟩
  refine ⟨S,⟨fun s => inc (h.unit s),?_,?_,?_,?_,?_,?_⟩,inc,q,hq,hqp,a,h.new_link x a le_rfl⟩
  · rintro s t y b hts ⟨n,hn,hb⟩
    exact ⟨n,hn.imp_right (fun hh => hts.trans hh),h.restrict hts hb⟩
  · rintro s y z b hyz ⟨n,hn,hb⟩
    exact ⟨n,hn,h.change (K.mult hyz (K.identical _)) hb⟩
  · rintro s y z b c ⟨n,hn,hb⟩ ⟨m,hm,hc⟩
    have hq' : n + m = 0 ∨ s ≤ q := by
      rcases hn with rfl|hh
      · rcases hm with rfl|hh
        · exact Or.inl (zero_add _)
        · exact Or.inr hh
      · exact Or.inr hh
    refine ⟨n+m,hq',?_⟩
    change (s,(y*z)*x^(n+m),b+c+(n+m) • a) ∈ R
    rw [zpow_add,add_zsmul,add_add_add_comm b c,← mul_assoc (y*z),mul_assoc y z,
      comm z (x^n),← mul_assoc y,mul_assoc (y*x^n)]
    exact h.mul hb hc
  · rintro s y b ⟨n,hn,hb⟩
    refine ⟨-n,hn.imp_left (fun e => by rw [e,neg_zero]),?_⟩
    change (s,y⁻¹*x^(-n),-b+(-n) • a) ∈ R
    rw [zpow_neg,neg_smul,comm y⁻¹,← mul_inv_rev,← neg_add]
    exact h.inv hb
  · rintro s y b hs ⟨n,hn,hb⟩
    rcases hn with rfl|hh
    · change (s,y*x^(0 : ℤ),b+(0 : ℤ) • a) ∈ R at hb
      rw [zpow_zero,mul_one,zero_smul,add_zero] at hb
      exact h.detect hs hb
    exact hd _ hs hh n y b hb
  · rintro s y b ⟨n,hn,hb⟩ j hj
    change (s,y*x^n,b+n • a) ∈ R at hb
    by_cases he : (b+n • a) j = 0
    · have ht : (n • a) j ≠ 0 := by
        intro e
        rw [Finsupp.add_apply,e,add_zero] at he
        exact hj he
      have hsq : s ≤ q := hn.resolve_left (fun e => ht (by rw [e,zero_smul,Finsupp.zero_apply]))
      have aj : a j ≠ 0 := fun e => ht (by rw [Finsupp.smul_apply,e,smul_zero])
      rcases ha j aj with rfl|hu
      · exact used.mono (Set.Subset.refl _) hsq
      exact hu.mono inc hsq
    exact (h.support hb _ he).mono inc le_rfl

theorem empty_good (K : Fiber κ B) :
    Good (K := K) {z | z.1 ≤ K.equal z.2.1 1 ∧ z.2.2 = 0} := by
  refine ⟨fun _ => ⟨K.identical _,rfl⟩,fun h h' => ⟨h.trans h'.1,h'.2⟩,
    fun h h' => ⟨(le_inf (h.trans (K.symmetric _ _)) h'.1).trans
      (K.congruence.trans _ _ _),h'.2⟩,?_,?_,fun _ h => iff_of_true h.1 h.2,?_⟩
  · rintro s y z b c ⟨hy,hb⟩ ⟨hz,hc⟩
    change s ≤ K.equal y 1 at hy
    change s ≤ K.equal z 1 at hz
    change b = 0 at hb
    change c = 0 at hc
    exact ⟨by simpa only [one_mul] using K.mult hy hz,by rw [hb,hc,zero_add]⟩
  · rintro s y b ⟨hy,hb⟩
    change s ≤ K.equal y 1 at hy
    change b = 0 at hb
    exact ⟨by simpa only [Fiber.congruence,inv_one] using hy.trans (K.congruence.inv y 1),
      by rw [hb,neg_zero]⟩
  · rintro s y b ⟨_,hb⟩ j hj
    change b = 0 at hb
    exact (hj (by rw [hb,Finsupp.zero_apply])).elim

end IU1639.NamedGroup.Abelian
