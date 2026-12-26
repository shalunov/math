import MBV.BdRootPath

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 460000
noncomputable section
universe u
namespace MixedBV.Wood.Orientation
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
open scoped Classical
variable {P : Type u} [Preorder P] {ρ : Cardinal.{u}}
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
variable {G : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage ρ)}
    {c d : PosetRO P} {r x y z : DeltaCount.Stage ρ}
    {T : Finset (DeltaCount.Stage ρ)}

/-- A nonzero piece cannot support a finite set with two distinct
neighbors at every point. -/
theorem no_core (ac : Acyclic G ⊤) (ht : T.Nonempty)
    (two : ∀ u ∈ T, ∃ v ∈ T, ∃ w ∈ T, v ≠ w ∧ c ≤ G.bit u v ∧ c ≤ G.bit u w) :
    c ≤ ⊥ := by
  apply (le_inf le_rfl (le_top.trans (ac T ht))).trans
  rw [inf_iSup_eq]
  refine iSup_le fun u => ?_
  obtain ⟨v,hv,w,hw,ne,e,f⟩ := two u.val u.property
  let i : T := ⟨v,hv⟩
  let j : T := ⟨w,hw⟩
  have n : i ≠ j := fun h => ne (congrArg Subtype.val h)
  have h : (⨅ y : T, ⨅ z : T, ⨅ _ : y ≠ z, (G.bit u.val y.val ⊓ G.bit u.val z.val)ᶜ) ≤
      (G.bit u.val v ⊓ G.bit u.val w)ᶜ :=
    ((iInf_le _ i).trans (iInf_le _ j)).trans (iInf_le _ n)
  exact (inf_le_inf (le_inf e f) h).trans_eq inf_compl_eq_bot

/-- Joining the endpoints of a nontrivial path to an outside vertex
would give a finite set with no leaf. -/
theorem no_cycle (ac : Acyclic G ⊤) (p : Path G c x y T) (out : z ∉ T) (ne : x ≠ y)
    (hx : c ≤ G.bit x z) (hy : c ≤ G.bit y z) : c ≤ ⊥ := by
  apply no_core ac (Finset.insert_nonempty z T)
  intro u hu
  rcases Finset.mem_insert.mp hu with rfl|h
  · exact ⟨x,Finset.mem_insert_of_mem p.source,y,Finset.mem_insert_of_mem p.target,
      ne,hx.trans_eq (G.symm _ _),hy.trans_eq (G.symm _ _)⟩
  rcases eq_or_ne u x with rfl|nx
  · obtain ⟨S,sub,q⟩ := p.reverse
    obtain ⟨v,hv,e⟩ := q.end_neighbor ne.symm
    exact ⟨v,Finset.mem_insert_of_mem (sub hv),z,Finset.mem_insert_self _ _,
      fun a => out (a ▸ sub hv),e,hx⟩
  rcases eq_or_ne u y with rfl|ny
  · obtain ⟨v,hv,e⟩ := p.end_neighbor ne
    exact ⟨v,Finset.mem_insert_of_mem hv,z,Finset.mem_insert_self _ _,
      fun a => out (a ▸ hv),e,hy⟩
  obtain ⟨v,hv,w,hw,n,e,f⟩ := p.internal h nx ny
  exact ⟨v,Finset.mem_insert_of_mem hv,w,Finset.mem_insert_of_mem hw,n,e,f⟩

/-- Two paths with the same initial point that avoid z cannot give
distinct final neighbors of z. -/
theorem no_fork (ac : Acyclic G ⊤) {U : Finset V} (p : Path G c r x T)
    (q : Path G c r y U) (a : z ∉ T) (b : z ∉ U) (ne : x ≠ y)
    (hx : c ≤ G.bit x z) (hy : c ≤ G.bit y z) : c ≤ ⊥ := by
  obtain ⟨S,sub,h⟩ := p.reverse
  obtain ⟨L,hl,w⟩ := h.join q
  exact no_cycle ac w (fun e => (Finset.mem_union.mp (hl e)).elim
    (fun v => a (sub v)) b) ne hx hy

/-- The two directions of a single edge cannot both extend a simple
path from the same initial point. -/
theorem no_reversal (ac : Acyclic G ⊤) {U : Finset V} (p : Path G c r x T)
    (q : Path G c r y U) (a : y ∉ T) (b : x ∉ U) (h : c ≤ G.bit y x) : c ≤ ⊥ := by
  cases p with
  | start => exact (b q.source).elim
  | @next v _ S path out e =>
    have m : v ∈ insert x S := Finset.mem_insert_of_mem path.target
    exact no_fork ac path q out b (fun eq => a (eq ▸ m)) e h

#print axioms no_core
#print axioms no_cycle
#print axioms no_fork
#print axioms no_reversal
end MixedBV.Wood.Orientation
end
