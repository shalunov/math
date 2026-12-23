module
public import OpenPacketOrderExact
public import MenuGraftDegreeExact
public import SmallCoverMenus

@[expose] public section
open scoped Cardinal
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.OpenReceiver
open IU.ValencyUpper MenuNormalization OpenMenu PacketGraft MenuGraft
noncomputable section

/-- One small receiving menu per usable level, containing a nonempty
bank so that every exit can receive its full number of child packets. -/
structure Bank (P : Palette.{u}) (κ m : Cardinal.{u}) where
  cutoff : Cardinal.{u}
  cap : cutoff < κ
  infinite : ℵ₀ ≤ cutoff
  lower : m < cutoff
  menu : ∀ q : DegreeCode κ, Set (OpenMenu.Packet P κ m q.value)
  menuBound : ∀ q, Cardinal.mk (menu q) ≤ q.value
  usable : ∀ q, cutoff ≤ q.value → (menu q).Nonempty
  above : ∀ q, (menu q).Nonempty → cutoff ≤ q.value

namespace Bank
variable {P : Palette.{u}} {κ m : Cardinal.{u}} (M : Bank P κ m)

abbrev MenuChoice (q : DegreeCode κ) := M.menu q
abbrev Slot (q : DegreeCode κ) := M.MenuChoice q × (q.value).ord.ToType

structure Letter where
  q : DegreeCode κ
  slot : M.Slot q
  childOf : Option κ.ord.ToType

abbrev Letter.Local {M : Bank P κ m} (a : M.Letter) := a.slot.1.val
abbrev X (a : M.Letter) := (a.Local.points : Type u)
abbrev B (a : M.Letter) := (a.Local.tags : Type u)

def pointCode (a : M.Letter) : M.X a ↪ κ.ord.ToType :=
  (⟨Subtype.val,Subtype.val_injective⟩ : M.X a ↪ a.q.value.ord.ToType).trans
    (cardinalPrefix a.q.value_lt.le)

theorem mk_letter_le (hκ : ℵ₀ ≤ κ) : Cardinal.mk M.Letter ≤ κ := by
  let I := DegreeCode κ
  let F (q : I) := M.Slot q × (Option κ.ord.ToType)
  let f (a : M.Letter) : Σ q : I,F q := ⟨a.q,a.slot,a.childOf⟩
  have hf : Function.Injective f := by
    rintro ⟨q,x,p⟩ ⟨q',x',p'⟩ h
    have he : q = q' := congrArg Sigma.fst h
    subst q'
    have h₁ : (x,p) = (x',p') := eq_of_heq (Sigma.mk.inj h).2
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₁
    rfl
  have hQ : Cardinal.mk I ≤ κ := (Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType κ)
  have hO : Cardinal.mk (Option κ.ord.ToType) = κ := by
    rw [Cardinal.mk_option,Cardinal.mk_ord_toType,Cardinal.add_one_eq hκ]
  have hF (q : I) : Cardinal.mk (F q) ≤ κ := by
    simp only [F,Slot,Cardinal.mk_prod,Cardinal.lift_id,Cardinal.mk_ord_toType,hO]
    exact (mul_le_mul' ((mul_le_mul' ((M.menuBound q).trans q.value_lt.le) q.value_lt.le).trans_eq
      (Cardinal.mul_eq_self hκ)) le_rfl).trans_eq (Cardinal.mul_eq_self hκ)
  apply (Cardinal.mk_le_of_injective hf).trans
  rw [Cardinal.mk_sigma]
  exact (Cardinal.sum_le_sum _ (fun _ => κ) hF).trans (by
    rw [Cardinal.sum_const']
    exact (mul_le_mul' hQ le_rfl).trans_eq (Cardinal.mul_eq_self hκ))

/-- A start needs a bridge, because only its artificial parent is later
dropped. A continuation names the *actual* previous exit point. -/
def AcceptTail : M.Letter → List M.Letter → Prop
  | a, [] => a.childOf = none ∧ Cardinal.mk (a.Local.sys.members a.Local.first) = 2
  | a, t :: T => AcceptTail t T ∧
      ∃ x : M.X t, a.childOf = some (M.pointCode t x) ∧ t.Local.exit x = some a.q

structure Address where
  tip : M.Letter
  past : List M.Letter
  valid : M.AcceptTail tip past

theorem mk_address_le (hκ : ℵ₀ ≤ κ) : Cardinal.mk M.Address ≤ κ := by
  let f (a : M.Address) : List M.Letter := a.tip :: a.past
  have hf : Function.Injective f := by
    rintro ⟨x,p,h⟩ ⟨y,q,h'⟩ he
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    rfl
  exact (Cardinal.mk_le_of_injective hf).trans
    ((Cardinal.mk_list_le_max _).trans (max_le hκ (M.mk_letter_le hκ)))

def previous (a : M.Address) (h : a.past ≠ []) : M.Address := by
  cases hp : a.past with
  | nil => exact (h hp).elim
  | cons t T =>
    have ha := a.valid
    rw [hp] at ha
    exact ⟨t,T,ha.1⟩

def localX (a : M.Address) : Type u := M.X a.tip
def localB (a : M.Address) : Type u := M.B a.tip

def port (a : M.Address) : Option (M.localX a) :=
  if a.past = [] then none else some a.tip.Local.parent

theorem previous_spec (a : M.Address) (h : a.past ≠ []) :
    ∃ x : M.localX (M.previous a h), a.tip.childOf = some (M.pointCode (M.previous a h).tip x) ∧
      (M.previous a h).tip.Local.exit x = some a.tip.q := by
  rcases a with ⟨tip,past,hValid⟩
  cases past with
  | nil => exact (h rfl).elim
  | cons t T => exact hValid.2

theorem previous_lt (a : M.Address) (h : a.past ≠ []) :
    (M.previous a h).past.length < a.past.length := by
  rcases a with ⟨tip,past,hValid⟩
  cases past with
  | nil => exact (h rfl).elim
  | cons t T => exact Nat.lt_succ_self _

theorem previous_point_owned (a : M.Address) (h : a.past ≠ [])
    {x : M.localX (M.previous a h)}
    (hx : (M.previous a h).tip.Local.exit x = some a.tip.q) :
    some x ≠ M.port (M.previous a h) := by
  unfold port
  split
  · intro he
    cases he
  · intro he
    have hEq := Option.some.inj he
    rw [hEq,(M.previous a h).tip.Local.parentLabel] at hx
    cases hx

def up (a : M.Address) :
    Option (Σ j : M.Address, {x : M.localX j // some x ≠ M.port j}) :=
  if h : a.past ≠ [] then
    let x := (M.previous_spec a h).choose
    some ⟨M.previous a h,⟨x,M.previous_point_owned a h (M.previous_spec a h).choose_spec.2⟩⟩
  else none

def frame : Graft M.Address M.localX M.localB where
  localSys i := i.tip.Local.sys
  port := M.port
  index i := i.past.length
  up := M.up
  proper := by
    intro i j x h
    unfold up at h
    split at h
    · rename_i hi
      have hh : M.previous i hi = j := congrArg Sigma.fst (Option.some.inj h)
      rw [← hh]
      exact M.previous_lt i hi
    · cases h
  port_iff := by
    intro i
    classical
    by_cases h : i.past = []
    · simp [port,up,h]
    · simp [port,up,h]
      rfl

#print axioms mk_address_le
#print axioms frame


theorem previous_word (a : M.Address) (h : a.past ≠ []) :
    a.past = (M.previous a h).tip :: (M.previous a h).past := by
  rcases a with ⟨tip,past,hValid⟩
  cases past with
  | nil => exact (h rfl).elim
  | cons t T => rfl

theorem up_data {z a : M.Address} {x : M.frame.Owned a}
    (h : M.up z = some (⟨a,x⟩ : M.frame.Points)) :
    z.past = a.tip :: a.past ∧ z.tip.childOf = some (M.pointCode a.tip x.val) ∧
      a.tip.Local.exit x.val = some z.tip.q := by
  classical
  have hz : z.past ≠ [] := by
    intro he
    simp [up,he] at h
  let k := M.previous z hz
  let u : M.frame.Owned k :=
    ⟨(M.previous_spec z hz).choose,M.previous_point_owned z hz (M.previous_spec z hz).choose_spec.2⟩
  have he : some (⟨k,u⟩ : M.frame.Points) = some ⟨a,x⟩ := by
    have h' := h
    rw [up,dite_eq_left hz] at h'
    exact h'
  have ht : k = a := congrArg Sigma.fst (Option.some.inj he)
  subst a
  have hu : u = x := eq_of_heq (Sigma.mk.inj (Option.some.inj he)).2
  subst x
  exact ⟨ M.previous_word z hz,(M.previous_spec z hz).choose_spec⟩

def grow (a : M.Address) {d : DegreeCode κ} (x : M.frame.Owned a)
    (h : a.tip.Local.exit x.val = some d) (s : M.Slot d) : M.Address where
  tip := ⟨d,s,some (M.pointCode a.tip x.val)⟩
  past := a.tip :: a.past
  valid := ⟨a.valid,x.val,rfl,h⟩

theorem up_grow (a : M.Address) {d : DegreeCode κ} (x : M.frame.Owned a)
    (h : a.tip.Local.exit x.val = some d) (s : M.Slot d) :
    M.up (M.grow a x h s) = some ⟨a,x⟩ := by
  classical
  let z := M.grow a x h s
  have hz : z.past ≠ [] := List.cons_ne_nil _ _
  rw [up,dite_eq_left hz]
  let v : M.frame.Owned a :=
    ⟨(M.previous_spec z hz).choose,M.previous_point_owned z hz (M.previous_spec z hz).choose_spec.2⟩
  have hv : v = x := by
    apply Subtype.ext
    apply (M.pointCode a.tip).injective
    have hC := (M.previous_spec z hz).choose_spec.1
    exact (Option.some.inj hC).symm
  change some (⟨a,v⟩ : M.frame.Points) = some ⟨a,x⟩
  exact congrArg (fun w : M.frame.Owned a => some (⟨a,w⟩ : M.frame.Points)) hv

#print axioms up_data
#print axioms up_grow


def childrenEquiv (a : M.Address) {d : DegreeCode κ} (x : M.frame.Owned a)
    (h : a.tip.Local.exit x.val = some d) :
    M.Slot d ≃ ChildAt M.frame ⟨a,x⟩ := by
  let g (s : M.Slot d) : ChildAt M.frame ⟨a,x⟩ := ⟨M.grow a x h s,M.up_grow a x h s⟩
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro u v he
    have hName := congrArg (fun z : ChildAt M.frame ⟨a,x⟩ => z.val.tip) he
    exact eq_of_heq (Letter.mk.inj hName).2.1
  · rintro ⟨⟨⟨d',s,p⟩,past,hB⟩,hy⟩
    obtain ⟨hh,hu,hz⟩ := M.up_data hy
    have he : d' = d := Option.some.inj (hz.symm.trans h)
    subst d'
    change past = a.tip :: a.past at hh
    change p = some (M.pointCode a.tip x.val) at hu
    subst past
    subst p
    exact ⟨s,rfl⟩

theorem used_above (a : M.Address) : M.cutoff ≤ a.tip.q.value :=
  M.above a.tip.q ⟨a.tip.slot.1.val,a.tip.slot.1.property⟩

theorem child_count (a : M.Address) {d : DegreeCode κ} (x : M.frame.Owned a)
    (h : a.tip.Local.exit x.val = some d) : Cardinal.mk (ChildAt M.frame ⟨a,x⟩) = d.value := by
  have hb := (M.used_above a).trans (a.tip.Local.exitAbove x.val d h)
  have hi := M.infinite.trans hb
  have hf : Cardinal.mk (M.MenuChoice d) ≠ 0 :=
    Cardinal.mk_ne_zero_iff.mpr ((M.usable d hb).to_subtype)
  rw [← Cardinal.mk_congr (M.childrenEquiv a x h)]
  simp only [Slot,Cardinal.mk_prod,Cardinal.lift_id,Cardinal.mk_ord_toType]
  rw [Cardinal.mul_eq_max_of_aleph0_le_right hf hi,max_eq_right (M.menuBound d)]

theorem child_card_bound (a : M.Address) {d : DegreeCode κ} (x : M.frame.Owned a)
    (h : a.tip.Local.exit x.val = some d) (i : ChildAt M.frame ⟨a,x⟩) :
    Cardinal.mk (M.localX i.val) ≤ d.value := by
  have he : i.val.tip.q = d := Option.some.inj ((M.up_data i.property).2.2.symm.trans h)
  exact i.val.tip.Local.point_bound.trans_eq (congrArg DegreeCode.value he)

theorem child_has_port (a : M.Address) (x : M.frame.Owned a)
    (i : ChildAt M.frame ⟨a,x⟩) :
    ∃ p : M.localX i.val, some p = M.frame.port i.val ∧
      ∃ y : M.localX i.val, (M.frame.localSys i.val).graph.Adj p y := by
  have hp := (M.up_data i.property).1
  have hn : i.val.past ≠ [] := hp.symm ▸ List.cons_ne_nil _ _
  refine ⟨i.val.tip.Local.parent,by
    change some i.val.tip.Local.parent = M.port i.val
    exact (ite_eq_right hn).symm,?_⟩
  let S := i.val.tip.Local.sys
  let t := i.val.tip.Local.first
  have hh : i.val.tip.Local.parent ∈ S.members t := (i.val.tip.Local.parentOnly t).mpr rfl
  rw [i.val.tip.Local.clears] at hh
  obtain ⟨y,hy⟩ := hh
  exact ⟨y,iSup_adj.mpr ⟨t,hy⟩⟩

theorem no_child_off_exit (a : M.Address) (x : M.frame.Owned a)
    (h : a.tip.Local.exit x.val = none) : ∀ i, M.frame.up i ≠ some ⟨a,x⟩ := by
  intro i hi
  have hh := (M.up_data hi).2.2
  rw [h] at hh
  cases hh

theorem receiver_degree (a : M.Address) (x : M.frame.Owned a) :
    valency M.frame.gluedSystem.graph ⟨a,x⟩ = a.tip.Local.wanted x.val := by
  cases h : a.tip.Local.exit x.val with
  | none =>
    have hw := closed_degree_exact M.frame ⟨a,x⟩ (M.no_child_off_exit a x h)
    change valency M.frame.gluedSystem.graph ⟨a,x⟩ = _ at hw
    exact hw.trans (by simp [Packet.wanted,h]; rfl)
  | some d =>
    have hAbove := a.tip.Local.exitAbove x.val d h
    have hi := M.infinite.trans ((M.used_above a).trans hAbove)
    exact (exit_degree_exact M.frame ⟨a,x⟩ d.value hi
      (a.tip.Local.point_bound.trans hAbove) (M.child_count a x h)
      (M.child_card_bound a x h) (M.child_has_port a x)).trans (by simp [Packet.wanted,h])

theorem receiver_full_internal (a : M.Address) (x : M.frame.Owned a)
    (h : a.tip.Local.wanted x.val ≤ m) :
    FillsStar a.tip.Local.sys.graph M.frame.gluedSystem.graph (M.frame.pointIn a) x.val :=
  M.frame.closed_owned_star x (M.no_child_off_exit a x
    (a.tip.Local.internal_is_protected_of_m_lt_b (M.lower.trans_le (M.used_above a)) h))

theorem receiver_size (hκ : ℵ₀ ≤ κ) :
    Cardinal.mk M.frame.Points ≤ κ :=
  glued_size_arbitrary M.frame hκ (M.mk_address_le hκ)
    (fun a => a.tip.Local.point_bound.trans a.tip.q.value_lt.le)

theorem receiver_cap (x : M.frame.Points) :
    valency M.frame.gluedSystem.graph x < κ := by
  rcases x with ⟨a,x⟩
  exact (M.receiver_degree a x).trans_lt (a.tip.Local.wanted_lt a.tip.q.value_lt)

theorem receiver_no_cycle : CycleFree M.frame.gluedSystem.incidence :=
  M.frame.glued_incidence_cycleFree (fun a => a.tip.Local.parent) (fun a => a.tip.Local.connected)
    (fun a => a.tip.Local.acyclic) (fun a => by
      change M.port a = some a.tip.Local.parent ∨ M.port a = none
      unfold port
      split
      · exact Or.inr rfl
      · exact Or.inl rfl)

theorem receiver_exact_blocks :
    ∀ K, OrdinaryBlocks.IsMaximalBlock M.frame.gluedSystem.graph K ↔
      ∃! t, K = M.frame.gluedSystem.piece t :=
  InternalSparse.maximal_iff_system_piece M.frame.gluedSystem M.receiver_no_cycle
    (fun t => InternalSparse.SplitCompletion.nonseparable_map _ (t.1.tip.Local.whole t.2))

#print axioms childrenEquiv
#print axioms receiver_degree
#print axioms receiver_full_internal
#print axioms receiver_cap
#print axioms receiver_exact_blocks

end Bank
end
end IU.Root.BlockIncidence.OpenReceiver
