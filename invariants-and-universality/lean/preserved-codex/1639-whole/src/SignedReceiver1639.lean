import PieceLifts1639

/-! A single target before the guest is chosen. The cardinal θ is used
for the auxiliary groups of all sections, never as the final label bound. -/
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
variable {C' : Type} [CommGroup C'] {T : Canvas μ B C'} {L : Fiber μ B}
  {hg : ClassTwo L.Point} {U : Projection T L.congruence hg} {l : ℕ}
  {A : Type} [AddCommGroup A] {t : A →+ A →+ Additive C} {h : ∀ x : A, m • x = 0}
open PairingGroup

theorem net_pair (Z : Core B C) (hs : #A ≤ K) :
    Net K (pairValue Z.D t) := by
  obtain ⟨f,hf⟩ := Z.net
  have hk := second_regular.{0}.aleph0_le
  have hi : #(A × A × Slot K) ≤ K :=
    IU1635.prod_bound hk hs (IU1635.prod_bound hk hs (mk_ord_toType _).le)
  refine net_of_family hi (fun i => ⟨i.1,i.2.1,Additive.ofMul (f i.2.2)⟩) fun x =>
    (hf x.center.toMul).trans (iSup_le fun i => ?_)
  exact le_iSup_of_le (x.left,x.right,i) (pair_intro rfl rfl le_rfl)

theorem center_map (Z : Core B C) (hc : Thin K B) (hl : Net K L.congruence) :
    ∃ J : Subgroup.center L.Point →* C, Agrees Z.D J :=
  Z.receive _ _ (net_subgroup second_regular.aleph0_le hc hl (Subgroup.center L.Point))
    (fun x y => Subtype.ext (Subgroup.mem_center_iff.mp y.property x.val))

theorem receive_large (Z : Core B C) (hc : Thin K B) (hcount : #(Index B (Slot Theta)) ≤ Theta)
    (hs : Streams K B) (hA : #A ≤ K) (hn : ∀ x : A, n • x = 0)
    (ht : LocalHandles Z.D n t) (hd : n ∣ m) (h2 : n ∣ m.choose 2) :
    ∃ (H : Type) (_ : Group H) (D : EqValue B H), Net K D ∧ Bounds m n H ∧
      ∀ X : Fiber Theta B, X.p = ⊤ → Net K X.congruence → Bounds m n X.Point →
        ∃ e, Realizes X.congruence D ⊤ e := by
  have hk := second_regular.{0}.aleph0_le
  have hθ := hk.trans second_lt_fourth.le
  have hm : ∀ x : A, m • x = 0 := fun x => nsmul_zero_of_dvd (hn x) hd
  have hsize : #(Slice t hm) ≤ Theta := slice_size hθ (hA.trans second_lt_fourth.le) Z.size
  let R := Roster.make (sliceEq Z.D t hm) hsize
  let F := fib R ⊤
  have hnet : Net K (sliceEq Z.D t hm) :=
    net_subgroup hk hc (net_pair Z hA) (Slice t hm)
  have hnF : Net K F.congruence := net_roster hnet hsize
  have hbF : Bounds m n F.Point := point_bounds R (slice_bounds hn h2)
  let S := Roster.make F.congruence (F.bounded hcount)
  let E := fib S ⊤
  have hnE : Net K E.congruence := net_roster hnF _
  refine ⟨ℕ → E.Point,inferInstance,tails E.congruence,net_sequences hs E rfl hnE,
    pi_bounds (point_bounds S hbF),fun X htop hX hG => ?_⟩
  obtain ⟨C',i,⟨T⟩⟩ := canvas_exists hθ hcount
  obtain ⟨U⟩ := project_exists T X.congruence hG.two (X.bounded hcount)
  obtain ⟨J,hJ⟩ := center_map Z hc hX
  let j := axisMap J hG t hm
  have hj : Agrees R.D j := axis_agrees Z hJ hG
  have he : Agrees S.D ((pointHom R ⊤).comp j) := fun a b =>
    (pt_exact R (j a) (j b)).trans (hj a b)
  rw [← htop]
  apply limit_map (n := n) U he
  intro l
  obtain ⟨W⟩ := U.basis hG l
  obtain ⟨V,hV⟩ := shrink W
  obtain ⟨u,a,hc',hp⟩ := local_lifts Z J V (basis_bound hc hX V hV) hG hd ht hm
  exact ⟨V,match_pieces (R := R) hbF.two (axis_central J hG) V u a hc' hp⟩

theorem receive (P : Type) [Preorder P] (h : GCH.{0}) (hB : #(PosetRO P) ≤ Theta)
    (r : Resources P) (hd : n ∣ m) (h2 : n ∣ m.choose 2) :
    ∃ (H : Type) (_ : Group H) (D : EqValue (PosetRO P) H), Net K D ∧ Bounds m n H ∧
      ∀ X : Fiber K (PosetRO P), Bounds m n X.Point → ∃ e, Realizes X.congruence D X.p e := by
  obtain ⟨C,inst,⟨Z⟩⟩ := core_exists h hB
  obtain ⟨A,ai,t,ha,hn,ht⟩ := form_exists Z r.square n
  obtain ⟨H,hi,D,hnet,hb,hrec⟩ := receive_large Z r.thin r.count r.streams ha hn ht hd h2
  refine ⟨H,hi,D,hnet,hb,fun X hx => ?_⟩
  let R := Roster.make X.congruence (point_size h hB X)
  obtain ⟨e,he⟩ := hrec (fib R ⊤) rfl (net_roster (net_points X) _) (point_bounds R hx)
  let f := pointHom R ⊤
  refine ⟨e ∘ f,fun x y => ?_,fun x y q _ => ?_⟩
  · simp only [Function.comp_apply,map_mul]
    exact le_top.trans (he.mul _ _)
  exact (pt_iff R le_top x y).symm.trans (he.localEq _ _ q le_top)

end IU1639.NamedGroup.Successive
