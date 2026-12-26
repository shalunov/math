import IU1637Cohen

/-! §16.3.8, lines 3476–3486. Keep a fixed supply of coordinates for
each host. Transport conditions and entire Boolean truth values by the
same permutation of words, leaving every probe position unchanged. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace IU1638
open Cardinal Set
universe u v
variable {κ θ : Cardinal.{u}}

/-- When the space is larger than κ, the extra κ places avoid S. A
partial injection on the union of S and T extends over both unused
complements by their full cardinality. -/
private theorem reserveAux {X : Type u} (hκ : ℵ₀ ≤ κ) (hX : κ ≤ #X)
    (S : Set X) (hS : #S ≤ κ) :
    ∃ L : Set X, #L ≤ κ ∧ S ⊆ L ∧ ∀ T : Set X, #T ≤ κ →
      ∃ e : Equiv.Perm X, (∀ i ∈ S, e i = i) ∧ MapsTo e T L := by
  classical
  rcases hX.eq_or_lt with h | h
  · exact ⟨univ, mk_univ.le.trans h.ge, subset_univ _,
      fun _ _ => ⟨Equiv.refl _, fun _ _ => rfl, fun _ _ => mem_univ _⟩⟩
  have : Infinite X := Cardinal.infinite_iff.2 (hκ.trans h.le)
  have hc := mk_compl_of_infinite S (hS.trans_lt h)
  obtain ⟨f⟩ := (Cardinal.le_def κ.ord.ToType (↥Sᶜ)).mp
    ((mk_ord_toType κ).trans_le (h.le.trans_eq hc.symm))
  let g : κ.ord.ToType → X := fun i => (f i).val
  have hg (i) : g i ∉ S := (f i).property
  let L := S ∪ range g
  have hL : #L ≤ κ := (mk_union_le _ _).trans (add_le_of_le hκ hS
    (mk_range_le.trans_eq (mk_ord_toType κ)))
  refine ⟨L, hL, subset_union_left, ?_⟩
  intro T hT
  obtain ⟨a⟩ := (Cardinal.le_def (↥T) κ.ord.ToType).mp
    (hT.trans_eq (mk_ord_toType κ).symm)
  let U := S ∪ T
  let j : (↥U) → X := fun x =>
    if hx : x.val ∈ S then x.val else g (a ⟨x.val, x.property.resolve_left hx⟩)
  have hinj : Function.Injective j := by
    intro x y hxy
    unfold j at hxy
    split at hxy <;> split at hxy
    · exact Subtype.ext hxy
    · rename_i hx _
      exact (hg _ (hxy ▸ hx)).elim
    · rename_i _ hy
      exact (hg _ (hxy.symm ▸ hy)).elim
    · exact Subtype.ext (congrArg (fun t : ↥T => t.val) (a.injective
        (f.injective (Subtype.ext hxy))))
  have hU : #U < #X := ((mk_union_le _ _).trans (add_le_of_le hκ hS hT)).trans_lt h
  obtain ⟨e, he⟩ := extend_function_of_lt (s := U) (⟨j, hinj⟩ : (↥U) ↪ X)
    hU ⟨Equiv.refl _⟩
  refine ⟨e, ?_, ?_⟩
  · intro i hi
    exact (he ⟨i, Or.inl hi⟩).trans (dite_eq_left hi)
  · intro i hi
    have he' : e i = j ⟨i, Or.inr hi⟩ := he ⟨i, Or.inr hi⟩
    rw [he']
    unfold j
    split
    · rename_i hmem
      exact Or.inl hmem
    · exact Or.inr (mem_range_self _)

open IU1637Cohen EastonGround

/-- One reservation per host, made before any request or labels are known. -/
theorem reserve (hκ : ℵ₀ ≤ κ) (hkθ : κ ≤ θ) (hθ : Order.succ ℵ₀ ≤ θ)
    (S : Set (Word ℵ₀ θ)) (hS : #S ≤ κ) :
    ∃ L : Set (Word ℵ₀ θ), #L ≤ κ ∧ S ⊆ L ∧
      ∀ T : Set (Word ℵ₀ θ), #T ≤ κ →
        ∃ e : Equiv.Perm (Word ℵ₀ θ), (∀ i ∈ S, e i = i) ∧ MapsTo e T L :=
  reserveAux hκ (hkθ.trans_eq (word_card le_rfl hθ).symm) S hS

section Completions
variable {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]

/-- Push truth values forward using the existing dense pullback along
the inverse order isomorphism. -/
def completionIso (e : P ≃o Q) : PosetRO P ≃o PosetRO Q :=
  denseROIso e.symm (fun _ _ => e.symm.le_iff_le)
    (fun p => ⟨e p, (e.symm_apply_apply p).le⟩)

theorem completionIso_at (e : P ≃o Q) (p : P) (a : PosetRO P) :
    condition (e p) ≤ completionIso e a ↔ condition p ≤ a := by
  rw [condition_le_iff, condition_le_iff]
  change e.symm (e p) ∈ roSet a ↔ p ∈ roSet a
  rw [e.symm_apply_apply]

theorem completionIso_condition (e : P ≃o Q) (p : P) :
    completionIso e (condition p) = condition (e p) := by
  apply le_antisymm
  · apply (completionIso e).le_symm_apply.mp
    exact (completionIso_at e p _).mp (by rw [OrderIso.apply_symm_apply])
  · exact (completionIso_at e p _).mpr le_rfl

end Completions

variable (e : Equiv.Perm (Word ℵ₀ θ)) {S T L : Set (Word ℵ₀ θ)}
    {p : Cohen ℵ₀ θ} {a : PosetRO (Cohen ℵ₀ θ)}

/-- Renaming never touches the bit index. -/
def move : Cohen ℵ₀ θ ≃o Cohen ℵ₀ θ :=
  renameIso ℵ₀ (e.prodCongr (Equiv.refl _))

def moveRO : PosetRO (Cohen ℵ₀ θ) ≃o PosetRO (Cohen ℵ₀ θ) :=
  completionIso (move e)

theorem moveRO_condition (p : Cohen ℵ₀ θ) :
    moveRO e (condition p) = condition (move e p) :=
  completionIso_condition (move e) p

theorem move_retains (he : MapsTo e T L) (hp : Retains (coords T) p) :
    Retains (coords L) (move e p) := by
  change dom (rename (e.prodCongr (Equiv.refl _)) p) ⊆ coords L
  rw [rename_dom]
  rintro _ ⟨x, hx, rfl⟩
  exact he (hp hx)

theorem moveRO_support (he : MapsTo e T L) (ha : Supported (coords T) a) :
    Supported (coords L) (moveRO e a) := by
  intro q hq
  obtain ⟨r, rfl⟩ := (move e).surjective q
  have h := ha r ((completionIso_at (move e) r _).mp hq)
  have hm := (completionIso_at (move e) (IU1637Cohen.restrict (coords T) r) a).mpr h
  have ht := move_retains e he (project (coords T) r).property
  have hle : (project (coords L) (move e r)).val ≤ move e (project (coords T) r).val :=
    (project_le_iff _ ⟨_, ht⟩).mpr ((move e).monotone (weaken (coords T) r))
  exact (condition_mono hle).trans hm

theorem move_fix (he : ∀ i ∈ S, e i = i) (hp : Retains (coords S) p) :
    move e p = p := by
  let f := e.prodCongr (Equiv.refl (Carrier (ℵ₀ : Cardinal.{u})))
  have hf (x : Coord ℵ₀ θ) (hx : x ∈ dom p) : f x = x :=
    Prod.ext (he x.1 (hp hx)) rfl
  apply graph_ext
  change (rename f p).graph = p.graph
  apply Subset.antisymm
  · rintro ⟨x,b⟩ hx
    change (f.symm x, b) ∈ p.graph at hx
    have hfix := hf (f.symm x) (mem_dom.mpr ⟨_, hx⟩)
    rw [Equiv.apply_symm_apply] at hfix
    rwa [hfix]
  · rintro ⟨x,b⟩ hx
    have h := (rename_entry f p x b).mpr hx
    rwa [hf x (mem_dom.mpr ⟨_, hx⟩)] at h

/-- An event is unchanged if every word on which it is supported is
fixed. The test uses arbitrary conditions, including conditions involving
words outside the support. -/
theorem moveRO_fix (he : ∀ i ∈ S, e i = i) (ha : Supported (coords S) a) :
    moveRO e a = a := by
  have keep (q : Cohen ℵ₀ θ) (hq : condition q ≤ a) :
      condition (move e q) ≤ a := by
    have hle := (move e).monotone (weaken (coords S) q)
    rw [move_fix e he (project (coords S) q).property] at hle
    exact (condition_mono hle).trans (ha q hq)
  have back (q : Cohen ℵ₀ θ) (hq : condition q ≤ a) :
      condition q ≤ moveRO e a := by
    have h := (completionIso_at (move e) (project (coords S) q).val a).mpr (ha q hq)
    rw [move_fix e he (project (coords S) q).property] at h
    exact (condition_mono (weaken (coords S) q)).trans h
  apply le_antisymm
  · intro q hq
    obtain ⟨r, rfl⟩ := (move e).surjective q
    exact (condition_le_iff _ _).mp (keep r
      ((completionIso_at (move e) r a).mp ((condition_le_iff _ _).mpr hq)))
  · intro q hq
    exact (condition_le_iff _ _).mp (back q ((condition_le_iff _ _).mpr hq))

/-- Distinct columns cannot have even one-directional pointwise
implication on a single condition. Select a common unused bit position
and set it only in the first column. -/
theorem word_eq_of_bits (p : Cohen ℵ₀ θ) {w v : Word ℵ₀ θ}
    (h : ∀ n : Carrier ℵ₀, condition p ⊓ bit ℵ₀ (w,n) ≤ bit ℵ₀ (v,n)) :
    w = v := by
  by_contra ne
  have fresh : ∃ n : Carrier ℵ₀, n ∉ Prod.snd '' dom p := by
    by_contra! hn
    have hs : (univ : Set (Carrier ℵ₀)) ⊆ Prod.snd '' dom p := fun n _ => hn n
    have hm := (mk_le_mk_of_subset hs).trans_lt (mk_image_le.trans_lt p.small)
    rw [mk_univ, show #(Carrier (ℵ₀ : Cardinal.{u})) = ℵ₀ from mk_ord_toType _] at hm
    exact (lt_irrefl _) hm
  obtain ⟨n, hn⟩ := fresh
  have hf (i : Word ℵ₀ θ) : (i, n) ∉ dom p :=
    fun hi => hn ⟨(i, n), hi, rfl⟩
  have hw := bit_true (put_bit le_rfl p (w, n) (hf w) true)
  have hv := (le_inf (condition_mono (put_le le_rfl p (w, n) (hf w) true)) hw).trans (h n)
  rcases mem_insert_iff.mp ((bit_true_iff le_rfl _ _).mp hv) with e | old
  · exact ne (congrArg (fun t => t.1.1) e.symm)
  · exact hf v (mem_dom.mpr ⟨_, old⟩)

end IU1638
end

#print axioms IU1638.reserve
#print axioms IU1638.completionIso_condition
#print axioms IU1638.moveRO_condition
#print axioms IU1638.move_retains
#print axioms IU1638.moveRO_support
#print axioms IU1638.moveRO_fix
#print axioms IU1638.word_eq_of_bits
