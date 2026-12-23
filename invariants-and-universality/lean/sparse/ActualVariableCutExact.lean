module
public import MenuCutExact
public import VariablePacketCutExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.ActualVariableCut
open PacketCut MenuCut VariablePacketCut
noncomputable section

variable {V B : Type u} (S : System V B) (root : V) (hConn : S.incidence.Preconnected)
variable (b₀ : Cardinal.{u})

abbrev orient := FullOrientation S root hConn

def weightRule : Rule (V := V ⊕ B) where
  initial _ := b₀
  switch
    | .inl x, b => if b ≤ childWeight S root hConn x then some (childWeight S root hConn x) else none
    | .inr _, _ => none
  monotone := by
    rintro (x|x) b d h
    · change (if b ≤ childWeight S root hConn x then some (childWeight S root hConn x) else none) = some d at h
      split at h
      · exact (Option.some.inj h) ▸ ‹b ≤ childWeight S root hConn x›
      · cases h
    · cases h

abbrev cutCell (x : V ⊕ B) : Cell (V ⊕ B) :=
  cell (orient S root hConn) (weightRule S root hConn b₀) x

theorem keepAt_eq (b : Cardinal.{u}) {x y : V ⊕ B} :
    KeepAt (orient S root hConn) (weightRule S root hConn b₀) b x y ↔
      (cutBelow S root hConn b).R x y := by
  rcases x with (x|x)
  · change ((True ∧ _) ∧ (if b ≤ childWeight S root hConn x then some (childWeight S root hConn x)
       else none) = none) ↔ (childWeight S root hConn x < b ∧ _)
    by_cases h : b ≤ childWeight S root hConn x
    · simp [h,not_lt.mpr h]
    · simp [h,lt_of_not_ge h]
  · change ((True ∧ _) ∧ (none : Option Cardinal.{u}) = none) ↔ (True ∧ _)
    simp

theorem true_cone_of_key {z x : V ⊕ B} (h : (cutCell S root hConn b₀ z).head = z) :
    cutCell S root hConn b₀ x = cutCell S root hConn b₀ z ↔
      Relation.ReflTransGen (cutBelow S root hConn (cutCell S root hConn b₀ z).scale).R z x := by
  refine (exact_cell_cone (orient S root hConn) (weightRule S root hConn b₀) h x).trans ?_
  let s := (cutCell S root hConn b₀ z).scale
  let A := orient S root hConn
  let F := weightRule S root hConn b₀
  have h₁ : KeepAt A F s ≤ (cutBelow S root hConn s).R :=
    fun _ _ h => (keepAt_eq S root hConn b₀ s).mp h
  have h₂ : (cutBelow S root hConn s).R ≤ KeepAt A F s :=
    fun _ _ h => (keepAt_eq S root hConn b₀ s).mpr h
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hg ih => exact ih.tail (h₁ _ _ hg)
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hg ih => exact ih.tail (h₂ _ _ hg)

abbrev Key := {z : V ⊕ B // (cutCell S root hConn b₀ z).head = z}


theorem scale_ge_start (z : V ⊕ B) : b₀ ≤ (cutCell S root hConn b₀ z).scale := by
  induction z using (below_wf (orient S root hConn)).induction with
  | h z ih =>
    by_cases h : ∃ x, (orient S root hConn).R x z
    · exact (ih h.choose ((orient S root hConn).raises h.choose_spec)).trans
        (scale_monotone _ _ h.choose_spec)
    · exact (le_refl b₀).trans_eq
        (congrArg Cell.scale (cell_root (orient S root hConn) (weightRule S root hConn b₀) h)).symm

theorem scale_lt_ambient {κ : Cardinal.{u}} (hκ : b₀ < κ)
    (hFree : CycleFree S.incidence) (hD : ∀ x, valency S.graph x < κ) (z : V ⊕ B) :
    (cutCell S root hConn b₀ z).scale < κ := by
  induction z using (below_wf (orient S root hConn)).induction with
  | h z ih =>
    by_cases h : ∃ x, (orient S root hConn).R x z
    · obtain ⟨w,hw⟩ := h
      have hi := ih w ((orient S root hConn).raises hw)
      change (cell (orient S root hConn) (weightRule S root hConn b₀) z).scale < κ
      rw [cell_child (orient S root hConn) (weightRule S root hConn b₀) hw]
      cases w with
      | inl x =>
        change (Option.elim (if (cutCell S root hConn b₀ (.inl x)).scale ≤ childWeight S root hConn x
          then some (childWeight S root hConn x) else none) (cutCell S root hConn b₀ (.inl x))
          (fun d => (⟨z,d⟩ : Cell (V ⊕ B)))).scale < κ
        split
        · exact (child_weight_below_degree S root hConn (fun {_ _ _ _} a b =>
            InternalSparse.tag_unique S hFree a.ne (S.supported a).1 (S.supported a).2
              (S.supported b).1 (S.supported b).2) x).trans_lt (hD x)
        · exact hi
      | inr t => exact hi
    · exact (congrArg Cell.scale (cell_root (orient S root hConn) (weightRule S root hConn b₀)
        h)).trans_lt hκ

theorem parent_of_nonroot_key (hFree : CycleFree S.incidence)
    (i : Key S root hConn b₀) (h : i.val ≠ .inl root) :
    ∃ x : V, ∃ t : B, i.val = .inr t ∧
      (orient S root hConn).R (.inl x) (.inr t) ∧
      (cutCell S root hConn b₀ (.inl x)).scale ≤ (cutCell S root hConn b₀ i.val).scale ∧
      (cutCell S root hConn b₀ i.val).scale = childWeight S root hConn x := by
  obtain ⟨w,hw⟩ := rootOrientation_parent_exists S.incidence (.inl root) hConn hFree h
  have he := cut_relation_of_new_cell (orient S root hConn) (weightRule S root hConn b₀) hw i.property
  rcases i with ⟨(z|t),hi⟩ <;> rcases w with (x|c)
  · exact (show False from actual_wrapper_adj S.incidence (.inl root) hConn hw).elim
  · cases he
  · change (if (cutCell S root hConn b₀ (.inl x)).scale ≤ childWeight S root hConn x
        then some (childWeight S root hConn x) else none) =
        some (cutCell S root hConn b₀ (.inr t)).scale at he
    split at he
    · exact ⟨x,t,rfl,hw,(Option.some.inj he) ▸ ‹_ ≤ childWeight S root hConn x›,(Option.some.inj he).symm⟩
    · cases he
  · exact (show False from actual_wrapper_adj S.incidence (.inl root) hConn hw).elim

theorem earlier_packet_owner (hFree : CycleFree S.incidence)
    (i : Key S root hConn b₀) (h : i.val ≠ .inl root) :
    ∃ x : V, (orient S root hConn).R (.inl x) i.val ∧
      (orient S root hConn).rank (cutCell S root hConn b₀ (.inl x)).head
          < (orient S root hConn).rank i.val := by
  obtain ⟨x,t,he,hP,_,_⟩ := parent_of_nonroot_key S root hConn b₀ hFree i h
  have hR := reaches_cell_head (orient S root hConn) (weightRule S root hConn b₀) (.inl x)
  have hRk := kept_rank (orient S root hConn) (weightRule S root hConn b₀) hR
  exact ⟨x,he.symm ▸ hP,hRk.trans_lt ((orient S root hConn).raises (he.symm ▸ hP))⟩

#print axioms true_cone_of_key
#print axioms scale_ge_start
#print axioms scale_lt_ambient
#print axioms parent_of_nonroot_key
#print axioms earlier_packet_owner

end
end IU.Root.BlockIncidence.ActualVariableCut
