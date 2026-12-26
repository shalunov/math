import MBV.Capped

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section
universe u

namespace MixedBV
open Set Cardinal Ordinal Order EastonGround SparseSpectrum
variable {P : Type u} [Preorder P] {r : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage r
local notation "I" => Index r

namespace Walks

/-- The list records successive ports in reverse order. A new
step needs only the maximum of the previous level and its own. -/
def level (l : Levels r) (x : V) : List V → I
  | [] => l.rank x
  | a :: w => max (level l x w) (l.rank a)

theorem bounded (l : Levels r) (i : I) (x : V) (w : List V) (h : level l x w ≤ i) :
    ∃ z : {z // l.rank z ≤ i}, ∃ v : List {z // l.rank z ≤ i},
      (z.val, v.map Subtype.val) = (x,w) := by
  induction w with
  | nil => exact ⟨⟨x,h⟩,[],rfl⟩
  | cons a w ih =>
    rw [level,max_le_iff] at h
    obtain ⟨z,v,hv⟩ := ih h.1
    refine ⟨z,⟨a,h.2⟩ :: v,?_⟩
    exact congrArg (fun b : V × List V => (b.1, a :: b.2)) hv

/-- One ground system of levels works for all guest graphs. All
finite walks at a fixed level still form a small set, since the
singular cardinal is strictly greater than the countable cardinal. -/
theorem levels (hr : r.IsSingular) (l : Levels r) :
    ∃ m : Levels r, ∃ e : V × List V ≃ V, ∀ x w, m.rank (e (x,w)) = level l x w := by
  have hω : ℵ₀ < r := lt_of_le_of_ne hr.aleph0_le
    (fun e => hr.not_isRegular (e ▸ isRegular_aleph0))
  have hv : #V = r := mk_ord_toType _
  have he : #(V × List V) = #V := by
    let _ : Nonempty V := mk_ne_zero_iff.1 (hv.trans_ne (aleph0_pos.trans hω).ne')
    simp only [mk_prod,Cardinal.lift_id,mk_list_eq_max,hv,max_eq_right hω.le,
      mul_eq_max hω.le hω.le,max_self]
  obtain ⟨e⟩ := Cardinal.eq.1 he
  let rank (z : V) := level l (e.symm z).1 (e.symm z).2
  have hx (x w) : rank (e (x,w)) = level l x w := by
    unfold rank
    rw [Equiv.symm_apply_apply]
  refine ⟨⟨rank,?_,?_⟩,e,hx⟩
  · intro i
    let A := {x : V // l.rank x ≤ i}
    let f (b : A × List A) : V := e (b.1.val,b.2.map Subtype.val)
    have hs : {z | rank z ≤ i} ⊆ range f := by
      intro z hz
      obtain ⟨x,v,h⟩ := bounded l i (e.symm z).1 (e.symm z).2 hz
      exact ⟨(x,v),(congrArg e h).trans (e.apply_symm_apply z)⟩
    apply ((mk_le_mk_of_subset hs).trans mk_range_le).trans_lt
    simp only [mk_prod,Cardinal.lift_id]
    exact mul_lt_of_lt hω.le (l.small i) ((mk_list_le_max A).trans_lt
      (max_lt_iff.2 ⟨hω,l.small i⟩))
  · intro k hk
    obtain ⟨i,hi⟩ := l.wide k hk
    let f (z : {z // l.rank z ≤ i}) : {z // rank z ≤ i} :=
      ⟨e (z.val,[]),(hx z.val []).trans_le z.property⟩
    have hf : Function.Injective f := fun _ _ h =>
      Subtype.ext (congrArg Prod.fst (e.injective (congrArg Subtype.val h)))
    exact ⟨i,hi.trans (mk_le_of_injective hf)⟩

/-- Boolean truth that the indicated walk ends at y. A port may
be undefined, in which case that branch contributes nothing. -/
def endpoint (port : V → V → V → B) (x : V) : List V → V → B
  | [], y => if x = y then ⊤ else ⊥
  | a :: w, y => ⨆ z, endpoint port x w z ⊓ port z a y

theorem endpoint_unique {port : V → V → V → B}
    (hp : ∀ x a y z, y ≠ z → Disjoint (port x a y) (port x a z))
    (x : V) (w : List V) (y z : V) (hne : y ≠ z) :
    Disjoint (endpoint port x w y) (endpoint port x w z) := by
  induction w generalizing y z with
  | nil =>
    rcases eq_or_ne x y with rfl|h
    · rw [endpoint,endpoint,ite_eq_right hne]
      exact disjoint_bot_right
    · rw [endpoint,ite_eq_right h]
      exact disjoint_bot_left
  | cons a w ih =>
    apply disjoint_iff_inf_le.2
    rw [endpoint,endpoint,iSup_inf_eq]
    apply iSup_le
    intro u
    rw [inf_iSup_eq]
    apply iSup_le
    intro v
    rcases eq_or_ne u v with rfl|h
    · exact (inf_le_inf inf_le_right inf_le_right).trans (disjoint_iff_inf_le.1 (hp u a y z hne))
    · exact (inf_le_inf inf_le_left inf_le_left).trans (disjoint_iff_inf_le.1 (ih u v h))

/-- Choose an address at the least attainable level, breaking ties
by disjointizing the full Boolean cover. -/
theorem least_address (m : Levels r) (F : V → B) (ht : (⨆ a, F a) = ⊤) :
    ∃ D : V → B, (⨆ a, D a) = ⊤ ∧ (∀ a b, a ≠ b → Disjoint (D a) (D b)) ∧
      (∀ a, D a ≤ F a) ∧ ∀ a b, m.rank b < m.rank a → Disjoint (D a) (F b) := by
  let U (i : I) := ⨆ a : {a // m.rank a = i}, F a.val
  have hu : (⨆ i, U i) = ⊤ := by
    apply top_unique
    rw [← ht]
    exact iSup_le fun a => le_iSup_of_le (m.rank a)
      (le_iSup_of_le (⟨a,rfl⟩ : {b // m.rank b = m.rank a}) le_rfl)
  let C (a : V) := F a ⊓ (⨆ i : Iio (m.rank a), U i.val)ᶜ
  have hc : (⨆ a, C a) = ⊤ := by
    apply top_unique
    rw [← hu,← leastRead_cover]
    apply iSup_le
    intro i
    change (⨆ a : {a // m.rank a = i}, F a.val) ⊓ (⨆ j : Iio i, U j.val)ᶜ ≤ _
    rw [iSup_inf_eq]
    apply iSup_le
    intro a
    apply le_iSup_of_le a.val
    unfold C
    rw [a.property]
  obtain ⟨D,hd,hle,dis⟩ := arbitrary_cover_partition C hc
  refine ⟨D,hd,dis,fun a => (hle a).trans inf_le_left,?_⟩
  intro a b h
  have hF : F b ≤ ⨆ i : Iio (m.rank a), U i.val :=
    le_iSup_of_le (⟨m.rank b,h⟩ : Iio (m.rank a))
      (le_iSup_of_le (⟨b,rfl⟩ : {z // m.rank z = m.rank b}) le_rfl)
  exact disjoint_iff_inf_le.2 ((inf_le_inf ((hle a).trans inf_le_right) hF).trans
    (disjoint_iff_inf_le.1 disjoint_compl_left))

end Walks

/-- The singular-degree condition gives a common ground system of
small levels. Positions and bounds remain genuinely Boolean-valued. -/
theorem rank_walks (hr : r.IsSingular) (l : Levels r) :
    ∃ m : Levels r, ∀ G : BooleanSimpleGraph B V, Capped l G → Ranked m G := by
  obtain ⟨m,e,he⟩ := Walks.levels hr l
  refine ⟨m,?_⟩
  rintro G ⟨tag,port,ht,hp,hs⟩
  let F (x a : V) := Walks.endpoint port (e.symm a).1 (e.symm a).2 x
  have at_walk (x z w) : F x (e (z,w)) = Walks.endpoint port z w x := by
    unfold F
    rw [Equiv.symm_apply_apply]
  have full (x : V) : (⨆ a, F x a) = ⊤ := by
    apply top_unique
    apply le_iSup_of_le (e (x,[]))
    rw [at_walk,Walks.endpoint,ite_eq_left rfl]
  choose pos hpos hd hle hmin using fun x => Walks.least_address m (F x) (full x)
  choose t htt ht' hdt using fun x => arbitrary_cover_partition (tag x) (ht x)
  refine ⟨pos,t,hpos,hd,?_,htt,hdt,?_⟩
  · intro x y a hn
    exact (Walks.endpoint_unique hp (e.symm a).1 (e.symm a).2 x y hn).mono
      (hle x a) (hle y a)
  · intro x y a b i h
    obtain ⟨⟨z,w⟩,rfl⟩ := e.surjective a
    rw [he] at h
    apply bot_unique
    rw [inf_assoc _ (t x i)]
    refine (inf_le_inf le_rfl ((inf_le_inf (ht' x i) le_rfl).trans (hs x y i))).trans ?_
    rw [inf_iSup_eq]
    apply iSup_le
    intro u
    have hlt : m.rank (e (z,u.val :: w)) < m.rank b := by
      rw [he,Walks.level]
      exact (max_le_max le_rfl u.property).trans_lt h
    have hz := hle x (e (z,w))
    rw [at_walk] at hz
    have hstep : pos x (e (z,w)) ⊓ port x u.val y ≤ F y (e (z,u.val :: w)) := by
      rw [at_walk,Walks.endpoint]
      exact le_iSup_of_le x (inf_le_inf hz le_rfl)
    exact (le_inf (inf_le_left.trans inf_le_right)
      ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans hstep)).trans
        (disjoint_iff_inf_le.1 (hmin y b _ hlt))

#print axioms Walks.levels
#print axioms Walks.endpoint_unique
#print axioms Walks.least_address
#print axioms rank_walks
end MixedBV
end
