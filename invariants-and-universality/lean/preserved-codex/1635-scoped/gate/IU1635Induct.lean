import IU1635Chains
/-! Use the prefix version of the deciding antichain mask. At stage t
only the chain condition for the strictly earlier live predicate is
needed. Thus the density step can be run by well-founded induction. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1635
open Cardinal Order Set Ordinal EastonGround EastonBV EastonBV.Name LockedRows
open DeltaCount (Stage)
variable {Λ θ ν : Cardinal.{u}}
open ShelahActual
local notation "V" => Stage (succ ν)
local notation "T" => Stage θ
local notation "P" => Prep θ ν
local notation "B" => PosetRO P
local notation "Atom" => ExactAtom V
namespace Gates
variable {g : Gates θ ν}

local notation "L" => (ordLabel (Cardinal.ord (succ ν)))
namespace Script
variable (s : Script g)
open MixedSupport.Gate

variable {A : Set (Stage θ)}
theorem prior_pair (h : Hyp (succ ν) θ ν) (cap : Captures s.real) (hA : IsLowerSet A)
    (t : T) (ht : t ∈ A) (cc : EarlyCC g t) (x y : V) (p : g.OrderAt A) :
    ∃ q ≤ p, Ready s.real t x y q.val.1 q.val.2 ∧
      ∀ j, t ≤ j → ∀ a, (j,a) ∈ q.val.2.entries ↔ (j,a) ∈ p.val.2.entries := by
  let F := s.real
  obtain ⟨v,hv,w,hvw,hD,r,hr,hM⟩ := meets F t x y (MixedSupport.Gate.read g (isLowerSet_Iio t) p)
  obtain ⟨q,hq,eq,late⟩ := lift_unchanged g h.reg (isLowerSet_Iio t)
    (fun _ hj => hA (le_of_lt (mem_Iio.1 hj)) ht) p v hv
  subst v
  refine ⟨q,hq,⟨w,hvw.1,hvw.2,hD,?_⟩,fun j hj => late j (not_lt_of_ge hj)⟩
  intro e d b hb he hx hy
  apply vertical_below_of_mark F hvw.2
  rw [hr]
  have hc := fun e x y => (cap t).2 e x y
  simp only [sourceMask_cut] at hc
  rw [sourceGreedy_cut] at hM
  have hbound := Bank.bounds h.reg (fun k hk _ => h.gch k hk) x cc (fun z => Mark F.height (cut t z))
    (fun z => mark_total h.reg F.height (height_cofinal F h.reg) (cut t z))
    (fun u => g.mixed_gate (Eligible F t u))
    (fun _ z => (g.mixed_gate_live _ z).trans (live_le_cut g t z))
    (J := F.chain t) (F.transitive t) (cap t).1 hc e d x y b he hx hy r
  exact (le_inf le_rfl ((condition_mono hb).trans hM)).trans
    (hbound.trans (iSup_le fun v => mark_mono F.height (cut t r) v.property.le))

theorem complete_old (h : Hyp (succ ν) θ ν) (cap : Captures s.real) (hA : IsLowerSet A)
    (hc : ∀ t ∈ A, EarlyCC g t) {p : g.OrderAt A} (r : Fiber p) :
    ∃ q ≤ r, ∀ {t x y z w}, (t,.image x z) ∈ r.val.val.2.entries →
      (t,.image y w) ∈ r.val.val.2.entries → Ready s.real t x y q.val.val.1 q.val.val.2 := by
  let E := r.val.val.2.entries
  let I := E × E
  have hi : #I < ν := by
    rw [show I = (E × E) from rfl,mk_prod,Cardinal.lift_id]
    exact mul_lt_of_lt h.reg.aleph0_le r.val.val.2.small r.val.val.2.small
  let X (i : I) := atomSourceOrTarget i.1.val.2
  let Y (i : I) := atomSourceOrTarget i.2.val.2
  let D (i : I) (q : Fiber p) :=
    Ready s.real i.1.val.1 (X i) (Y i) q.val.val.1 q.val.val.2
  have hd (i : I) (q : Fiber p) : ∃ b ≤ q, D i b := by
    have ht := r.val.property.1 _ i.1.property
    obtain ⟨v,hv,hW,he⟩ := s.prior_pair h cap hA _ ht (hc _ ht) (X i) (Y i) q.val
    refine ⟨⟨v,?_⟩,hv,hW⟩
    intro j hj
    exact (Set.ext (he j (hj ht))).trans (q.property j hj)
  obtain ⟨q,hq,hD⟩ := meet_small_dense (fiber_closed h.reg p) hi D hd
    (fun _ _ _ h hh => ready_mono s.real hh h.1 h.2) r
  exact ⟨q,hq,fun {_ _ _ _ _} e f => hD (⟨_,e⟩,⟨_,f⟩)⟩

theorem complete_uncountable (h : Hyp (succ ν) θ ν) (cap : Captures s.real)
    (hA : IsLowerSet A) (hc : ∀ t ∈ A, EarlyCC g t) (ho : ℵ₀ < ν) :
    s.CompleteAt A := by
  classical
  intro p
  choose f hf using s.complete_old h cap hA hc (p := p)
  let u : Fiber p := ⟨p,fun _ _ => rfl⟩
  let I := ULift.{u} ℕ
  let r (i : I) := (f^[i.down]) u
  have hr : Antitone r := by
    have ha : Antitone (fun n : ℕ => f^[n] u) := by
      apply antitone_nat_of_succ_le
      intro n
      rw [Function.iterate_succ_apply']
      exact (hf _).1
    exact fun _ _ h => ha h
  have hi : #I < ν := by
    change #(ULift.{u} ℕ) < ν
    rw [mk_uLift,mk_nat,Cardinal.lift_aleph0]
    exact ho
  obtain ⟨q,hq,he⟩ := fiber_chain h.reg hi r hr
  refine ⟨q.val,hq (ULift.up 0),?_⟩
  intro t x y z w e m
  rw [he] at e m
  obtain ⟨i,hᵢ⟩ := mem_iUnion.mp e
  obtain ⟨j,hj⟩ := mem_iUnion.mp m
  let k := max i j
  have hw := (hf (r k)).2 ((hr (le_max_left i j)).2.2 hᵢ) ((hr (le_max_right i j)).2.2 hj)
  have hn : q ≤ f (r k) := by
    change q ≤ f ((f^[k.down]) u)
    have eq : f^[k.down + 1] u = f (f^[k.down] u) := Function.iterate_succ_apply' _ _ _
    rw [← eq]
    exact hq (ULift.up (k.down + 1))
  exact ready_mono s.real hw hn.1 hn.2

end Script
end Gates
end IU1635
