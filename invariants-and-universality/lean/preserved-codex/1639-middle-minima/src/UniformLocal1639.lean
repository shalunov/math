import MatchLifts1639

/-! One actual small Boolean presentation for every stabilized pair of exponents, chosen before the arbitrary named guest. -/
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
variable {C : Type u} [CommGroup C] {G H : Type u} [Group G] [Group H]
    {m n : ℕ}
variable {T : Canvas κ B C} {K : Fiber κ B} {hg : ClassTwo K.Point}
  {U : Projection T K.congruence hg} {a : SmallDivisible κ} {x y : K.Point}
variable {l : ℕ} {A : Type u} [AddCommGroup A] {t : A →+ A →+ Additive C}
  {h : ∀ x : A, m • x = 0}

theorem receive_all (T : Canvas κ B C) (hk : ℵ₀ ≤ κ) (hb : #B ≤ κ)
    (hc : #(Index B (Slot κ)) ≤ κ) (hA : HypothesisA κ)
    (hd : n ∣ m) (h2 : n ∣ m.choose 2) :
    ∃ (H : Type u) (_ : Group H) (R : EqValue B H), #H ≤ κ ∧ Bounds m n H ∧
      ∀ K : Fiber κ B, Bounds m n K.Point →
        ∃ e, Realizes K.congruence R K.p e := by
  obtain ⟨L,i,t,hl,hn,ht⟩ := handles_exists hk hA T.small n
  have hm : ∀ x : L, m • x = 0 := fun x => nsmul_zero_of_dvd (hn x) hd
  have hs : #(Slice t hm) ≤ κ := slice_size hk hl T.small
  let R := Roster.make (sliceEq T.D t hm) hs
  let F := fib R ⊤
  refine ⟨ℕ → F.Point,inferInstance,tails F.congruence,sequence_size hA.1 hc R,
    pi_bounds (point_bounds R (slice_bounds hn h2)),fun K hg => ?_⟩
  obtain ⟨U⟩ := project_exists T K.congruence hg.two (K.bounded hc)
  let j := into T U hg t hm
  have ha : Agrees R.D j := agree_into hg
  apply limit_map (n := n) U ha
  intro l
  obtain ⟨W⟩ := U.basis hg l
  exact ⟨W,match_lifts W hg (W.small hk hb) hd ht⟩

theorem stage_receiver [Nontrivial B] (hk : ℵ₀ ≤ κ) (hA : HypothesisA κ)
    (res : IU1631.Result B κ) {R : ℕ → B} (stable : StablePair p R) :
    ∃ H : Table κ B, localClass κ R p H := by
  obtain ⟨C,i,⟨T⟩⟩ := canvas_exists hk res.count.le
  obtain ⟨H,j,D,hs,hl,he⟩ := receive_all T hk res.size res.count.le hA
    (GroupLaws.n_dvd_m (decided p R)) (GroupLaws.n_dvd_choose (decided p R))
  exact ⟨_,stage_of_map hk stable hs D hl (fun K _ _ => he K)⟩

theorem bounded_stage (hk : ℵ₀ ≤ κ) (hA : HypothesisA κ)
    (i : Stage κ) (W : ℕ → AddStage i) : ∃ A : Table κ (AddStage i), atStage W A := by
  let : Nontrivial (AddStage i) := stage_nontrivial i
  have res := (stage_decoder (B := AddStage i) hk hA (stage_density hk i) (stage_ccc i)).1
  apply mix_stages
  intro p hp
  obtain ⟨q,hq,hqp,hs⟩ := stable_exponents W p hp
  exact ⟨q,hq,hqp,stage_receiver hk hA res hs⟩

theorem upper (hk : ℵ₀ ≤ κ) (hA : HypothesisA κ) (R : ℕ → AddFull κ)
    {p : AddFull κ} (ht : p ⊓ failsTwo κ R = ⊥) (t : Bool) :
    Family t p κ R (Order.succ κ) :=
  cover_at hk R (fun i W _ => bounded_stage hk hA i W) ht t

theorem minimum (hk : ℵ₀ < κ) (hA : HypothesisA κ) (R : ℕ → AddFull κ)
    {p : AddFull κ} (ha : ⊥ < p ⊓ nonabelian κ R) (ht : p ⊓ failsTwo κ R = ⊥) (t : Bool) :
    IsLeast {μ | Family t p κ R μ} (Order.succ κ) ∧
      number t p κ R = Order.succ κ := by
  have h : IsLeast {μ | Family t p κ R μ} (Order.succ κ) :=
    ⟨upper hk.le hA R ht t,fun _ h => named_middle_lower hk hA ha h⟩
  exact ⟨h,h.csInf_eq⟩

end IU1639.NamedGroup.Middle
