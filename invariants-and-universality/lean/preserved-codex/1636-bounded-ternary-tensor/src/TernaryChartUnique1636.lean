import TernaryChartCover1636

/-! Chart changes are unique: on a nonzero overlap for the same point,
the finite index sets must coincide and all real coordinates agree. -/
noncomputable section
namespace IU.Model1636.Hosts.Ternary.Chart
open Steps IU1632 IU1633 RealCount IU1645 TG
open Binary.Chart (Page Sheet Trace valid_inj trace_cases first_unique first_eq domain)
open scoped Classical
variable {A I M : Type} [CompleteBooleanAlgebra A] {p q : A}
  {r : V → RealName A} (hr : Bijection r)
  {s t : Sheet} {c : Coef s} {d : Coef t} {x : Page A s} {y : Page A t} {z w : Point A}

theorem vec_equiv [Fintype I] [Fintype M] {c : I → NZ} {d : M → NZ} {a : I → J} {b : M → J}
    (ha : Function.Injective a) (hb : Function.Injective b) (hv : vec c a = vec d b) :
    ∃ e : I ≃ M, ∀ i, a i = b (e i) := by
  choose f hf using fun i => vec_mem (hv ▸ vec_in c ha i : a i ∈ (vec d b).support)
  have g : Function.Bijective f := by
    constructor
    · intro i j he
      exact ha ((hf i).symm.trans ((congrArg b he).trans (hf j)))
    intro j
    obtain ⟨i,hi⟩ := vec_mem (hv.symm ▸ vec_in d hb j : b j ∈ (vec c a).support)
    exact ⟨i,hb ((hf i).trans hi)⟩
  exact ⟨Equiv.ofBijective f g,fun i => (hf i).symm⟩

theorem chart_match {a : s → J} {b : t → J}
    (hn : ⊥ < p) (hx : p ≤ domain x) (hy : p ≤ domain y)
    (ha : Trace r p x a) (hb : Trace r p y b) (he : vec c a = vec d b) :
    ∃ e : s ≃ t, (∀ i, i.val = (e i).val) ∧ ∀ i d, Agree p (x i d) (y (e i) d) := by
  obtain ⟨e,eq⟩ := vec_equiv (valid_inj hn hx ha) (valid_inj hn hy hb) he
  have g (i : s) (d : Fin 2) : Agree p (x i d) (y (e i) d) := by
    have h := ha i d
    rw [eq] at h
    exact fun n => (h n).trans (hb _ d n).symm
  exact ⟨e,fun i => first_unique hn (le_iInf_iff.mp hx i)
    ((first_eq e g i _ p le_rfl).mpr (le_iInf_iff.mp hy (e i))),g⟩

include hr in
theorem Represents.sheet (h : Represents r p c x z) (g : Represents r p d y z) (hn : ⊥ < p) :
    s=t := by
  by_contra he
  refine hn.not_ge (trace_cases hr x fun b bp a ha => trace_cases hr y fun c cb f hf => ?_)
  by_contra ne
  have hc := lt_of_le_not_ge bot_le ne
  have cp := cb.trans bp
  obtain ⟨e,hk,_⟩ := chart_match hc (cp.trans h.1) (cp.trans g.1) (ha.down cb) hf
    (ground_eq hc (h.2 c cp _ (ha.down cb)) (g.2 c cp f hf))
  apply he
  ext i
  constructor
  · intro hi
    exact (show (e ⟨i,hi⟩).val = i from (hk ⟨i,hi⟩).symm) ▸ (e ⟨i,hi⟩).property
  intro hi
  obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
  exact (show j.val = i from (hk j).trans (congrArg Subtype.val hj)) ▸ j.property

include hr in
theorem Represents.unique {d : Coef s} {y : Page A s} (h : Represents r p c x z)
    (g : Represents r p d y z) (i : s) (d : Fin 2) : Agree p (x i d) (y i d) := by
  apply below.mp
  refine trace_cases hr x fun b bp a ha => trace_cases hr y fun c cb f hf => ?_
  by_contra ne
  have hc := lt_of_le_not_ge bot_le (fun he => ne (he.trans bot_le))
  have cp := cb.trans bp
  obtain ⟨e,hk,he⟩ := chart_match hc (cp.trans h.1) (cp.trans g.1) (ha.down cb) hf
    (ground_eq hc (h.2 c cp _ (ha.down cb)) (g.2 c cp f hf))
  have hi := he i d
  rw [← show i = e i from Subtype.ext (hk i)] at hi
  exact ne (below.mpr hi)

include hr in
theorem Represents.functional (h : Represents r p c x z) (g : Represents r p c x w) :
    p ≤ z.agree w :=
  trace_cases hr x fun b bp a ha => (h.2 b bp a ha).eq (g.2 b bp a ha)

theorem Represents.move (h : Represents r p c x z) (he : p ≤ w.agree z) :
    Represents r p c x w := ⟨h.1,fun _ hb _ ha => (h.2 _ hb _ ha).move (hb.trans he)⟩

include hr in
theorem Represents.coefficients {d : Coef s} {y : Page A s}
    (h : Represents r p c x z) (g : Represents r p d y z) (hn : ⊥ < p) : c = d := by
  by_contra hne
  refine hn.not_ge (trace_cases hr x fun b bp a ha => ?_)
  by_contra he
  have hb := lt_of_le_not_ge bot_le he
  have hy : Trace r b y a := fun i k n =>
    (restrictAgree (h.unique hr g i k) bp n).symm.trans (ha i k n)
  have hv := ground_eq hb (h.2 b bp a ha) (g.2 b bp a hy)
  have hi := valid_inj hb (bp.trans h.1) ha
  apply hne
  funext i
  exact Subtype.ext ((coeff c hi i).symm.trans ((congrArg (fun v : X => v (a i)) hv).trans (coeff d hi i)))

theorem empty_rep (c : Coef ∅) (x : Page A (∅ : Sheet)) : Represents r p c x (group code).unit := by
  refine ⟨le_iInf fun i => False.elim (Finset.notMem_empty _ i.property),fun b _ a _ => ?_⟩
  have h : vec c a = 0 := by simp [vec]
  rw [h]; exact pointAt _ _

def opposite {I : Type} (c : I → NZ) (i : I) : NZ := ⟨-(c i).val,neg_ne_zero.mpr (c i).property⟩
theorem vec_neg [Fintype I] (c : I → NZ) (a : I → J) : vec (opposite c) a = -vec c a := by
  simp only [vec,opposite,Finsupp.single_neg,Finset.sum_neg_distrib]

theorem inv_rep (h : Represents r p c x z) : Represents r p (opposite c) x ((group code).inv z) := by
  refine ⟨h.1,fun b bp a ha => ?_⟩
  rw [vec_neg]
  exact (h.2 _ bp _ ha).neg

end IU.Model1636.Hosts.Ternary.Chart
