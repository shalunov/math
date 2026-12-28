import WindowLocal1636

/-! Read a total internal ordinal sequence on all its standard positions
by antichains. The Boolean support can be a proper nonzero piece. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A]

def bitSet (s : Hosts.N → A) : Name A := .sup Hosts.N tag s

theorem bitSet_at (s : Hosts.N → A) (ξ : Hosts.N) :
    mem (tag ξ) (bitSet s) = s ξ := by
  change (⨆ i : Hosts.N, s i ⊓ beq (tag ξ) (tag i)) = s ξ
  apply le_antisymm
  · refine iSup_le fun i => ?_
    by_cases e : ξ = i
    · subst i;exact inf_le_left
    · exact inf_le_right.trans (((ordinal_list _).apart _ _ e).le.trans bot_le)
  · exact le_iSup_of_le ξ (le_inf le_rfl reflN)

theorem bitSet_typed (V : Ultra A) (s : Hosts.N → A) :
    obj V (bitSet s) ∈ power (card V nu) := by
  rw [mem_power,card,ordinal,sub_obj]
  exact V.up (le_iInf fun i => le_himp_iff.mpr (tag_mem (show Hosts.N from i))) V.top

def readIndex (a : Name A) (i j : Hosts.V) := mem (pair (tag i) (tag j)) a

theorem address_indices (a : Name A) {q : A}
    (h : ∀ V : Ultra A, V.holds q → Arr (obj V a) (card V lam) (card V lam)) :
    ∃ b : Hosts.Sequence A, ∀ i j, q ⊓ (b i).piece j ≤ readIndex a i j := by
  let _ : Nonempty Hosts.V := Cardinal.mk_ne_zero_iff.mp
    ((mk_ord_toType lam).trans_ne (ne_of_gt (aleph0_pos.trans uncountable_lam)))
  have total (i : Hosts.V) : q ≤ ⨆ j, readIndex a i j := by
    refine detected fun V hv => (some_stage V lam (stable_edge a (tag i))
      (Q := fun j => Edge (obj V a) (obj V (tag i)) j) (fun _ => edge_obj V ..)).mp ?_
    exact (h V hv).value (x := obj V (tag i)) (V.up (tag_mem _) V.top)
  exact Classical.skolem.mp (fun i => Index.select (readIndex a i) (total i))

theorem select_address (L : Hosts.Ladder) (B C D : Name A) {p : A}
    (hp : ⊥ < p)
    (h : ∀ V : Ultra A, V.holds p →
      AllPatterns (obj V B) (obj V C) (obj V D) (obj V (windows L))) (s : Hosts.N → A) :
    ∃ q : A, ⊥ < q ∧ q ≤ p ∧ ∃ (t : Hosts.V) (a : Name A),
      ∀ V : Ultra A, V.holds q → PatternAt (obj V B) (obj V C) (obj V D)
        (obj V (windows L)) (obj V (bitSet s)) (obj V (tag t)) (obj V a) := by
  let P (V : Ultra A) (x a : Obj V) := PatternAt (obj V B) (obj V C) (obj V D)
        (obj V (windows L)) (obj V (bitSet s)) x a
  have l (x a : Name A) : Local (fun V => P V (obj V x) (obj V a)) :=
    (SectionName.raw B).pattern_at (.raw C) (.raw D) (.raw _) (.raw _) (.raw x) (.raw a)
  obtain ⟨f,hf,k⟩ := Local.lift (S := fun V x => ∃ a, P V x a)
    (fun x => Local.ex fun a => l x a)
  have meet : p ≤ ⨆ i : Hosts.V, f (tag i) := by
    exact detected fun V hv => (some_stage V lam hf (Q := fun x => ∃ a, P V x a)
      (fun x => k x V)).mp (h V hv _ (bitSet_typed V s))
  obtain ⟨q,hq,le,t,ht⟩ := Hosts.pick hp meet
  obtain ⟨a,ha⟩ := Local.select (S := fun V => P V (obj V (tag t))) (l (tag t))
  exact ⟨q,hq,le,t,a,fun V hv => ha V ((k _ V).mpr (V.up ht hv))⟩
end IU.Model1636.Extension
