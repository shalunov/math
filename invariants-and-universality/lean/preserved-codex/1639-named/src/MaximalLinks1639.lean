import ExtendLinks1639

/-! The maximal compatible family covers each label everywhere that
it is present. No bound on the cardinality of all sections is needed. -/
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

theorem maximal_links (K : Fiber κ B) : ∃ R : Links K, Maximal Good R := by
  obtain ⟨R,-,h⟩ := zorn_subset_nonempty {T : Links K | Good T} (by
    intro c hc hch hn
    obtain ⟨U,hu⟩ := hn
    have get {S : Links K} (h : S ∈ c) : Good S := hc h
    have incl {S : Links K} (h : S ∈ c) : S ⊆ ⋃₀ c := Set.subset_sUnion_of_mem h
    refine ⟨⋃₀ c,?_,fun _ h => incl h⟩
    change Good _
    refine ⟨fun s => incl hu ((get hu).unit s),?_,?_,?_,?_,?_,?_⟩
    · rintro s t y b hts ⟨T,hT,hb⟩
      exact incl hT ((get hT).restrict hts hb)
    · rintro s y z b hyz ⟨T,hT,hb⟩
      exact incl hT ((get hT).change hyz hb)
    · rintro s y z b d ⟨T,hT,hb⟩ ⟨W,hW,hd⟩
      rcases hch.total hT hW with h|h
      · exact incl hW ((get hW).mul (h hb) hd)
      · exact incl hT ((get hT).mul hb (h hd))
    · rintro s y b ⟨T,hT,hb⟩
      exact incl hT ((get hT).inv hb)
    · rintro s y b hs ⟨T,hT,hb⟩
      exact (get hT).detect hs hb
    · rintro s y b ⟨T,hT,hb⟩ j hj
      exact ((get hT).support hb j hj).mono (incl hT) le_rfl) _ (empty_good K)
  exact ⟨R,h⟩

theorem total_links (h : Maximal Good R) (comm : ∀ x y : K.Point, x*y=y*x)
    (i : Slot κ) : Used R (K.p ⊓ K.A.1 i) i := by
  intro p hp hpi
  by_contra he
  have hi : Fresh R p i := by
    intro q hq hqp x a hx
    by_contra ha
    obtain ⟨s,hs,hsq,hh⟩ := h.1.support hx i ha q hq le_rfl
    exact he ⟨s,hs,hsq.trans hqp,hh⟩
  obtain ⟨x,hx⟩ := K.extend_label (hpi.trans inf_le_left) i (hpi.trans inf_le_right)
  obtain ⟨S,hS,hR,q,hq,hqp,a,ha⟩ := extend h.1 comm hp hx hi
  exact he ⟨q,hq,hqp,x,hqp.trans hx,a,h.2 hS hR ha⟩

abbrev Target (κ : Cardinal.{u}) (m : ℕ) := Multiplicative (killedBy (SmallDivisible κ) m)
variable {m : ℕ}

theorem Good.killed (h : Good R) (hm : ∀ x : K.Point, x^m = 1) (hp : ⊥ < p)
    (hx : (p,x,a) ∈ R) : a ∈ killedBy (SmallDivisible κ) m := by
  apply mem_killedBy.mpr
  exact (h.detect hp (h.pow hx m)).mp (by rw [hm]; exact K.identical _)

def sends (R : Links K) (s : Target κ m ↪ Slot κ) (i j : Slot κ) (q : B) : Prop :=
  ∃ x : K.Point, q ≤ x.val i ∧ ∃ a : Target κ m, (q,x,a.toAdd.val) ∈ R ∧ s a = j

def relation (R : Links K) (s : Target κ m ↪ Slot κ) : Arrow κ B :=
  fun i j => ⨆ q : {q : B // sends R s i j q}, q.val

theorem split_rel {s : Target κ m ↪ Slot κ} {j : Slot κ} (h : Good R)
    (hh : q ≤ relation R s i j)
    (f : ∀ r : B, ⊥ < r → r ≤ q → ∀ (x : K.Point) (a : Target κ m),
      r ≤ x.val i → (r,x,a.toAdd.val) ∈ R → s a = j → r ≤ p) : q ≤ p := by
  refine split_join hh fun z r hr hz => ?_
  obtain ⟨x,hx,a,ha,he⟩ := z.property
  by_cases h₀ : r = ⊥
  · exact h₀.le.trans bot_le
  exact f r (bot_lt_iff_ne_bot.mpr h₀) hr x a (hz.trans hx) (h.restrict hz ha) he

theorem total_rel (h : Maximal Good R) (comm : ∀ x y : K.Point, x*y=y*x)
    (hm : ∀ x : K.Point, x^m = 1) (s : Target κ m ↪ Slot κ) (i : Slot κ) :
    K.p ⊓ K.A.1 i ≤ ⨆ j, relation R s i j := by
  by_contra hn
  have hp := positive_difference hn
  obtain ⟨q,hq,hqp,x,hx,a,ha⟩ := total_links h comm i _ hp inf_le_left
  let y : Target κ m := Multiplicative.ofAdd ⟨a,h.1.killed hm hq ha⟩
  have ht : q ≤ ⨆ j, relation R s i j :=
    le_iSup_of_le (s y) (le_iSup_of_le ⟨q,x,hx,y,ha,rfl⟩ le_rfl)
  exact hq.not_ge ((le_inf ht (hqp.trans inf_le_right)).trans_eq inf_compl_eq_bot)

end IU1639.NamedGroup.Abelian
