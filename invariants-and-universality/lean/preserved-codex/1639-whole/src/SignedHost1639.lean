import SignedReceiver1639

/-! Compression back to a κ-table, including the restriction to the
guest's actual typing condition and the internal variety test. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle
variable {B : Type} [CompleteBooleanAlgebra B] {p q r : B} {κ μ : Cardinal.{0}}
variable {C : Type} [CommGroup C] {G H : Type} [Group G] [Group H]
    {m n : ℕ}

variable (R : Roster κ B H)

def truncatePoint (p : B) (x : (fib R ⊤).Point) : (fib R p).Point where
  val i := p ⊓ x.val i
  typed i := inf_le_right.trans (x.typed i)
  small _ := inf_le_left
  cover := by
    rw [← inf_iSup_eq]
    exact le_inf le_rfl (le_top.trans x.cover)
  single i j := (inf_le_inf inf_le_right inf_le_right).trans (x.single i j)

theorem truncate_eq (hq : q ≤ p) (x y : (fib R ⊤).Point) :
    q ≤ (fib R p).congruence.eq (truncatePoint R p x) (truncatePoint R p y) ↔
    q ≤ (fib R ⊤).congruence.eq x y := by
  constructor
  · intro he
    exact le_iInf fun i => over fun _ hs hi =>
      ((fib R p).transports (hs.trans he) (i := i) (le_inf (hs.trans hq) hi)).trans inf_le_right
  intro he
  exact le_iInf fun i => over fun _ hs hi =>
    le_inf (hs.trans hq) ((fib R ⊤).transports (hs.trans he) (i := i) (hi.trans inf_le_right))

def truncateHom (p : B) : (fib R ⊤).Point →* (fib R p).Point :=
  MonoidHom.mk' (truncatePoint R p) (by
    intro x y
    refine Fiber.Point.ext fun i => ?_
    have hp : (truncatePoint R p (x*y)).val i ≤ (fib R p).p := inf_le_left
    refine (truncatePoint R p x).decide hp fun j _ hs hj =>
      (truncatePoint R p y).decide (hs.trans hp) fun k _ ht hk => ?_
    exact (fib R p).evaluate (ht.trans hj) hk ((fib R ⊤).product
      ((ht.trans hj).trans inf_le_right) (hk.trans inf_le_right)
      ((ht.trans hs).trans inf_le_right)))

theorem compress_arrow {X : Fiber κ B} {D : EqValue B G}
    (S : Subgroup G) (sz : #S ≤ κ) (hs : ∀ x, ⊤ ≤ ⨆ y : S, D.eq x y.val)
    {f : X.Point → G} (hf : Realizes X.congruence D X.p f) :
    ∃ F, X.p ≤ arrowTest X.A (Roster.make (pullEq D S.subtype) sz).A F := by
  let U := Roster.make (pullEq D S.subtype) sz
  obtain ⟨e,he⟩ := expand S sz hs
  let v := truncateHom U X.p
  let w := v ∘ e ∘ f
  have loc (x y : G) (q : B) (h : q ≤ X.p) :
      q ≤ (fib U X.p).congruence.eq (v (e x)) (v (e y)) ↔ q ≤ D.eq x y :=
    (truncate_eq U h _ _).trans (by rw [he])
  have hm (x y : X.Point) : w (x*y) = w x * w y := by
    apply ((fib U X.p).eq_iff _ _).mp
    change X.p ≤ (fib U X.p).congruence.eq (v (e (f (x*y)))) (v (e (f x)) * v (e (f y)))
    rw [← map_mul,← map_mul]
    exact (loc _ _ _ le_rfl).mpr (hf.mul x y)
  exact Fiber.realize_map (L := fib U X.p) rfl (MonoidHom.mk' w hm)
    (fun x y _ h => (hf.localEq _ _ _ h).trans (loc _ _ _ h).symm)

theorem sub_bounds (S : Subgroup G) (hb : Bounds m n G) : Bounds m n S := by
  refine ⟨fun x y z => Subtype.ext (hb.two x.val y.val z.val).eq,fun x => ?_,fun x y => ?_⟩
  · exact Subtype.ext (hb.powers x.val)
  exact Subtype.ext (hb.derived x.val y.val)

theorem stage_witness (P : Type) [Preorder P] (h : GCH.{0}) (hB : #(PosetRO P) ≤ Theta)
    (r : Resources P) {V : ℕ → PosetRO P} {b : PosetRO P} (hv : StablePair b V) :
    ∃ T : Table K (PosetRO P), localClass K V b T := by
  have hk := second_regular.{0}.aleph0_le
  obtain ⟨H,hi,D,hd,hb,hrec⟩ := receive P h hB r
    (GroupLaws.n_dvd_m (decided b V)) (GroupLaws.n_dvd_choose (decided b V))
  obtain ⟨S,hS,hs⟩ := small_closure hk hd
  let U := Roster.make (pullEq D S.subtype) hS
  refine ⟨U.A,model_roster U (active_bounds hv (sub_bounds S hb)),fun A => ?_⟩
  let z := b ⊓ (modelTest V A ⊓ modelTest (twoCode _) A)
  by_cases hz : z = ⊥
  · exact hz.le.trans bot_le
  let X : Fiber K (PosetRO P) :=
    ⟨A,z,inf_le_right.trans (inf_le_left.trans inf_le_left),slot_nonempty hk⟩
  have hp : ⊥ < X.p := bot_lt_iff_ne_bot.mpr hz
  obtain ⟨f,hf⟩ := hrec X (local_bounds hv X hp inf_le_left (inf_le_right.trans inf_le_left)
    (inf_le_right.trans inf_le_right))
  obtain ⟨F,hF⟩ := compress_arrow (X := X) S hS hs hf
  exact le_iSup_of_le F hF

theorem stage_host (h : GCH.{0}) {g : Gates} (a : First g) (i : Stage K)
    (V : ℕ → Cut g.Full i) : ∃ T : Table K (Cut g.Full i), atStage V T := by
  have hk := second_regular.{0}.aleph0_le
  let : Nonempty g.Full := a.live
  let : Nonempty (Short i) := ⟨IU1637Cohen.project _ (IU1637Cohen.blank le_rfl)⟩
  let : Nontrivial (Cut g.Full i) :=
    completion_nontrivial (Classical.arbitrary (g.Full × Short i))
  have hc := count_theta h (short_chain a.chain i)
    (IU1635.prod_bound (parameters h).big a.bound ((stage_size hk i).trans second_lt_fourth.le))
  apply mix_stages
  intro p hp
  obtain ⟨q,hq,hqp,hs⟩ := stable_exponents V p hp
  exact ⟨q,hq,hqp,stage_witness _ h hc.size (resources h a i) hs⟩

end IU1639.NamedGroup.Successive
