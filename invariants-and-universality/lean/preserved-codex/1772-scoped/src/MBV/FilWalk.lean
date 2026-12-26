import MBV.TailRead

/-! The filtration by all finite walks whose start and ports lie below
the cardinal cut. The intermediate vertices need not lie below that cut. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround SparseSpectrum

variable {P : Type u} [Preorder P] {ρ : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage ρ
private abbrev walkSlots (ρ r : Cardinal.{u}) := {x : DeltaCount.Stage ρ // x.toOrd.val < r.ord}
local notation "Slots" => walkSlots ρ

def walkCut (port : V → V → V → B) (r : Cardinal.{u}) (y : V) : B :=
  ⨆ u : Slots r × List (Slots r), Walks.endpoint port u.1.val (u.2.map Subtype.val) y

theorem walkCut_seed (port : V → V → V → B) {r : Cardinal.{u}}
    (x : V) (hx : x.toOrd.val < r.ord) : walkCut port r x = ⊤ := by
  apply top_unique
  unfold walkCut
  apply le_iSup_of_le ((⟨x,hx⟩,[]) : Slots r × List (Slots r))
  change ⊤ ≤ Walks.endpoint port x [] x
  rw [Walks.endpoint,ite_eq_left rfl]

theorem walkCut_step (port : V → V → V → B) {r : Cardinal.{u}}
    (x a y : V) (ha : a.toOrd.val < r.ord) :
    walkCut port r x ⊓ port x a y ≤ walkCut port r y := by
  unfold walkCut
  rw [iSup_inf_eq]
  apply iSup_le
  rintro ⟨u,w⟩
  apply le_iSup_of_le ((u,⟨a,ha⟩ :: w) : Slots r × List (Slots r))
  change Walks.endpoint port u.val (w.map Subtype.val) x ⊓ port x a y ≤
    Walks.endpoint port u.val (a :: w.map Subtype.val) y
  rw [Walks.endpoint]
  exact le_iSup_of_le x le_rfl

theorem walkCut_mono (port : V → V → V → B) {r s : Cardinal.{u}}
    (hrs : r ≤ s) (x : V) : walkCut port r x ≤ walkCut port s x := by
  let up (a : Slots r) : Slots s :=
    ⟨a.val,a.property.trans_le (Cardinal.ord_le_ord.mpr hrs)⟩
  unfold walkCut
  apply iSup_le
  rintro ⟨u,w⟩
  apply le_iSup_of_le (up u,w.map up)
  simp only [List.map_map]
  exact le_rfl

/-- A start and a finite list of ports determine at most one endpoint
on each Boolean piece. Unoccupied enumeration slots have value bottom. -/
theorem walkCut_small {port : V → V → V → B}
    (hp : ∀ x a y z, y ≠ z → Disjoint (port x a y) (port x a z))
    {r : Cardinal.{u}} (hr : ℵ₀ ≤ r) : ShortMenu r (walkCut port r) := by
  let U := Slots r × List (Slots r)
  let below (x : Slots r) : DeltaCount.Stage r := Ordinal.ToType.mk ⟨x.val.toOrd.val,x.property⟩
  have inj : Function.Injective below := by
    intro x y he
    have val := congrArg Subtype.val ((Ordinal.ToType.mk (o := r.ord)).injective he)
    exact Subtype.ext (Ordinal.ToType.mk.symm.injective (Subtype.ext val))
  have hs : #(Slots r) ≤ r := (mk_le_of_injective inj).trans_eq (mk_ord_toType _)
  have hl : #(List (Slots r)) ≤ r := (mk_list_le_max _).trans (max_le hr hs)
  have size : #U ≤ r := by
    unfold U
    simp only [mk_prod,Cardinal.lift_id]
    exact (mul_le_mul' hs hl).trans_eq ((mul_eq_max hr hr).trans (max_self r))
  obtain ⟨e⟩ := (Cardinal.le_def U (DeltaCount.Stage r)).mp (size.trans_eq (mk_ord_toType _).symm)
  let read (u : U) := Walks.endpoint port u.1.val (u.2.map Subtype.val)
  let f := Function.extend e read (fun _ _ => (⊥ : B))
  have at_walk (u : U) : f (e u) = read u := e.injective.extend_apply _ _ u
  have vacant (i : DeltaCount.Stage r) (h : ¬∃ u, e u = i) : f i = fun _ => ⊥ :=
    Function.extend_apply' read _ _ h
  refine ⟨f,?_,?_⟩
  · intro i y z hne
    by_cases hi : ∃ u, e u = i
    · obtain ⟨u,rfl⟩ := hi
      rw [at_walk]
      exact Walks.endpoint_unique hp _ _ y z hne
    rw [vacant i hi]
    exact disjoint_bot_left
  · intro y
    change (⨆ i, f i y) = ⨆ u : U, read u y
    apply le_antisymm
    · apply iSup_le
      intro i
      by_cases hi : ∃ u, e u = i
      · obtain ⟨u,rfl⟩ := hi
        rw [at_walk]
        exact le_iSup (fun w => read w y) u
      rw [vacant i hi]
      exact bot_le
    exact iSup_le fun u => le_iSup_of_le (e u) (by rw [at_walk])


/-- Every finite walk at a limit cut already occurs at a smaller cut
above k. No regularity or countable cofinality assumption is needed. -/
theorem walkCut_limit (port : V → V → V → B) {k r : Cardinal.{u}} (hk : k < r)
    (lim : ∀ a < r, succ a < r) (x : V) :
    walkCut port r x = ⨆ s : {s : Cardinal.{u} // k ≤ s ∧ s < r}, walkCut port s.val x := by
  let T := {s : Cardinal.{u} // k ≤ s ∧ s < r}
  refine le_antisymm ?_ (iSup_le fun s => walkCut_mono port s.property.2.le x)
  have raise (s : T) (a : Slots r) :
      ∃ t : T, s.val ≤ t.val ∧ a.val.toOrd.val < t.val.ord := by
    let n := a.val.toOrd.val.card
    have hn : n < r := Cardinal.lt_ord.mp a.property
    refine ⟨⟨max s.val (succ n),s.property.1.trans (le_max_left _ _),
      max_lt s.property.2 (lim _ hn)⟩,le_max_left _ _,?_⟩
    exact Cardinal.lt_ord.mpr ((lt_succ n).trans_le (le_max_right _ _))
  unfold walkCut
  apply iSup_le
  rintro ⟨u,w⟩
  have bounded (v : List (Slots r)) : ∃ s : T, ∀ y,
      Walks.endpoint port u.val (v.map Subtype.val) y ≤ walkCut port s.val y := by
    induction v with
    | nil =>
      obtain ⟨s,_,hs⟩ := raise ⟨k,le_rfl,hk⟩ u
      refine ⟨s,fun y => ?_⟩
      unfold walkCut
      exact le_iSup_of_le ((⟨u.val,hs⟩,[]) : Slots s.val × List (Slots s.val)) le_rfl
    | cons a v ih =>
      obtain ⟨s,hs⟩ := ih
      obtain ⟨t,hst,ha⟩ := raise s a
      refine ⟨t,fun y => ?_⟩
      rw [List.map_cons,Walks.endpoint]
      exact iSup_le fun z => (inf_le_inf ((hs z).trans (walkCut_mono port hst z)) le_rfl).trans
        (walkCut_step port z a.val y ha)
  obtain ⟨s,hs⟩ := bounded w
  exact le_iSup_of_le s (hs x)

#check walkCut
#check walkCut_seed
#check walkCut_step
#check walkCut_mono
#check walkCut_small
#check walkCut_limit
#print axioms walkSlots
#print axioms walkCut
#print axioms walkCut_seed
#print axioms walkCut_step
#print axioms walkCut_mono
#print axioms walkCut_small
#print axioms walkCut_limit
end MixedBV
end
