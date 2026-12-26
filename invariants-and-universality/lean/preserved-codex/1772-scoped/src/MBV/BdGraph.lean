import MBV.BdNames

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 450000
noncomputable section
universe u
namespace MixedBV.Wood
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
open scoped Classical
variable {P : Type u} [Preorder P] {ρ θ : Cardinal.{u}}
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
variable (L : Layout ρ θ) (ok : DeltaCount.Stage ρ → Branch ρ θ → PosetRO P)

/-- The edge to a child is present on precisely its allowed Boolean piece. -/
def host : BooleanSimpleGraph B V where
  bit i j := (⨆ b : {b // L.child i b = j}, ok i b.val) ⊔
    (⨆ b : {b // L.child j b = i}, ok j b.val)
  symm _ _ := sup_comm _ _
  loopless i := by
    have none : (⨆ b : {b // L.child i b = i}, ok i b.val) = ⊥ :=
      bot_unique (iSup_le fun b => (L.ne i b.val b.property).elim)
    rw [none,sup_idem]

theorem host_live (i : V) (b : Branch ρ θ) : ok i b ≤ (host L ok).bit i (L.child i b) :=
  le_sup_of_le_left (le_iSup (fun t : {t // L.child i t = L.child i b} => ok i t.val) ⟨b,rfl⟩)

theorem host_bound (i j : V) :
    (host L ok).bit i j ≤ (if L.par i = j ∧ i ≠ j then ⊤ else ⊥) ⊔
      ⨆ b : {b // L.child i b = j}, ok i b.val := by
  refine sup_le le_sup_right (iSup_le fun b => ?_)
  have p : L.par i = j := (congrArg L.par b.property.symm).trans (L.prev _ _)
  have ne : i ≠ j := b.property.symm.trans_ne (L.ne _ _)
  rw [ite_eq_left (And.intro p ne)]
  exact le_sup_of_le_left le_top

theorem host_exact (i : V) (b : Branch ρ θ) :
    (host L ok).bit i (L.child i b) = ok i b := by
  apply le_antisymm _ (host_live L ok i b)
  apply (host_bound L ok i _).trans
  have inc : L.ht i < L.ht (L.child i b) := by
    have h := L.lower (L.child i b) ((L.prev _ _).trans_ne (L.ne _ _).symm)
    rwa [L.prev] at h
  have hn : ¬ (L.par i = L.child i b ∧ i ≠ L.child i b) := by
    rintro ⟨p,ne⟩
    exact inc.not_ge ((congrArg L.ht p.symm).trans_le (L.lower i (p.trans_ne ne.symm)).le)
  rw [ite_eq_right hn,bot_sup_eq]
  exact iSup_le fun t => (congrArg (ok i) (L.childInj i t.property)).le

theorem host_targets (i j : V) (c : B) (h : c ⊓ (host L ok).bit i j ≠ ⊥) :
    L.par i = j ∨ ∃ b, L.child i b = j ∧ c ⊓ ok i b ≠ ⊥ := by
  by_cases p : L.par i = j
  · exact Or.inl p
  right
  by_contra none
  apply h
  apply bot_unique
  apply (inf_le_inf le_rfl (host_bound L ok i j)).trans
  rw [ite_eq_right (fun h => p h.1),bot_sup_eq,inf_iSup_eq]
  exact iSup_le fun b => (not_not.mp (fun ne => none ⟨b.val,b.property,ne⟩)).le

theorem host_tree (i j : V) (h : (host L ok).bit i j ≠ ⊥) :
    L.par i = j ∨ L.par j = i := by
  rcases host_targets L ok i j ⊤ (by rwa [top_inf_eq]) with p|⟨b,rfl,_⟩
  · exact Or.inl p
  exact Or.inr (L.prev _ _)

private theorem max_height (T : Finset V) (h : T.Nonempty) :
    ∃ i ∈ T, ∀ j ∈ T, L.ht j ≤ L.ht i := by
  induction T using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty h).elim
  | @insert x S _ ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨i,hi,m⟩ := ih hs
      rcases le_total (L.ht i) (L.ht x) with le|le
      · refine ⟨x,Finset.mem_insert_self _ _,fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl|a
        · exact le_rfl
        exact (m j a).trans le
      · refine ⟨i,Finset.mem_insert_of_mem hi,fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl|a
        · exact le
        exact m j a
    · refine ⟨x,Finset.mem_insert_self _ _,fun j hj => ?_⟩
      have e := (Finset.mem_insert.mp hj).resolve_right (fun hj => hs ⟨j,hj⟩)
      rw [e]

/-- At greatest height in any finite restriction only the parent can remain. -/
theorem host_acyclic : Acyclic (host L ok) ⊤ := by
  intro T ht
  obtain ⟨i,hi,m⟩ := max_height L T ht
  have only (j : T) (h : (host L ok).bit i j.val ≠ ⊥) : L.par i = j.val := by
    rcases host_tree L ok i j.val h with p|p
    · exact p
    have ne : i ≠ j.val := fun e => h (e ▸ (host L ok).loopless i)
    have lower := L.lower j.val (p.trans_ne ne)
    rw [p] at lower
    exact (lower.not_ge (m _ j.property)).elim
  apply le_iSup_of_le (⟨i,hi⟩ : T)
  refine le_iInf fun x => le_iInf fun y => le_iInf fun ne => ?_
  change ⊤ ≤ ((host L ok).bit i x.val ⊓ (host L ok).bit i y.val)ᶜ
  by_cases hx : (host L ok).bit i x.val = ⊥
  · rw [hx,bot_inf_eq,compl_bot]
  have hy : (host L ok).bit i y.val = ⊥ := by
    by_contra hn
    exact ne (Subtype.ext ((only x hx).symm.trans (only y hn)))
  rw [hy,inf_bot_eq,compl_bot]

theorem host_small {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) (i : V) (c : B)
    (size : #{b | c ⊓ ok i b ≠ ⊥} ≤ a) :
    #{j | c ⊓ (host L ok).bit i j ≠ ⊥} ≤ a := by
  let S := {b | c ⊓ ok i b ≠ ⊥}
  let f (b : S) := L.child i b.val
  have sub : {j | c ⊓ (host L ok).bit i j ≠ ⊥} ⊆ {L.par i} ∪ range f := by
    intro j hj
    rcases host_targets L ok i j c hj with h|⟨b,h,hb⟩
    · exact Or.inl h.symm
    exact Or.inr ⟨⟨b,hb⟩,h⟩
  exact (mk_le_mk_of_subset sub).trans ((mk_union_le _ _).trans
    (Cardinal.add_le_of_le ha ((mk_singleton _).trans_le (one_le_aleph0.trans ha))
      (mk_range_le.trans size)))

#print axioms host
#print axioms host_live
#print axioms host_bound
#print axioms host_exact
#print axioms host_targets
#print axioms host_tree
#print axioms max_height
#print axioms host_acyclic
#print axioms host_small
end MixedBV.Wood
end
