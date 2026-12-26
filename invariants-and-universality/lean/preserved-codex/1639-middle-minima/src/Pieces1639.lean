import NamedEntry1639

/-! Cyclic coordinates supported on pieces of a Boolean algebra. On each
piece the available coordinates span an ordinary additive subgroup. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632
namespace IU1639.NamedGroup.Middle
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B] {p q r : B}
variable {D : Type u} [AddCommGroup D] {A : B → AddSubgroup D}
    {S T : Set (B × D)} {x y : D}

def span (S : Set (B × D)) (p : B) : AddSubgroup D :=
  AddSubgroup.closure {x | ∃ b, (b,x) ∈ S ∧ p ≤ b}

theorem basic (h : (q,x) ∈ S) (hp : p ≤ q) : x ∈ span S p :=
  AddSubgroup.subset_closure ⟨q,h,hp⟩

theorem move (hs : S ⊆ T) (hp : q ≤ p) : span S p ≤ span T q :=
  AddSubgroup.closure_mono <| by
    rintro x ⟨r,hr,he⟩
    exact ⟨r,hs hr,hp.trans he⟩

theorem smaller (hp : q ≤ p) : span S p ≤ span S q := move (Set.Subset.refl _) hp

theorem span_le {P : AddSubgroup D} (h : ∀ b x, (b,x) ∈ S → p ≤ b → x ∈ P) :
    span S p ≤ P :=
  (AddSubgroup.closure_le P).mpr <| by
    rintro x ⟨b,hb,he⟩
    exact h b x hb he

theorem added (h : y ∈ span (insert (q,x) S) p) :
    y ∈ span S p ∨ p ≤ q ∧ ∃ k : ℤ, y - k • x ∈ span S p := by
  have R : span (insert (q,x) S) p ≤ span S p ⊔ AddSubgroup.zmultiples x := by
    apply span_le
    rintro b a (h|h) hb
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact (show AddSubgroup.zmultiples _ ≤ _ from le_sup_right)
        (AddSubgroup.mem_zmultiples _)
    exact (show span S p ≤ _ from le_sup_left) (basic h hb)
  by_cases he : p ≤ q
  · obtain ⟨a,ha,b,hb,e⟩ := AddSubgroup.mem_sup.mp (R h)
    obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
    exact Or.inr ⟨he,k,by rw [← e,add_sub_cancel_right];exact ha⟩
  refine Or.inl (span_le (S := insert (q,x) S) (p := p) ?_ h)
  rintro b a (e|e) hb
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact (he hb).elim
  exact basic e hb

def Indep (S : Set (B × D)) : Prop :=
  ∀ i ∈ S, ∀ p : B, ⊥ < p → p ≤ i.1 → ∀ k : ℤ, k • i.2 ∈ span (S \ {i}) p → k • i.2 = 0

theorem independent_insert (hS : Indep S) (h : ∀ r, ⊥ < r → r ≤ p →
    ∀ k : ℤ, k • x ∈ span S r → k • x = 0) : Indep (insert (p,x) S) := by
  rintro i (hi|hi) r hr he k hk
  · subst i
    exact h r hr he k (move (show insert (p,x) S \ {(p,x)} ⊆ S from fun _ ha => ha.1.resolve_left ha.2) le_rfl hk)
  by_cases hv : i = (p,x)
  · subst i
    exact h r hr he k (move (show insert (p,x) S \ {(p,x)} ⊆ S from fun _ ha => ha.1.resolve_left ha.2) le_rfl hk)
  have hh : insert (p,x) S \ {i} ⊆ insert (p,x) (S \ {i}) := by
    rintro a ⟨ha,hh⟩
    exact ha.imp_right (fun ha => ⟨ha,hh⟩)
  apply hS i hi r hr he k
  rcases added (move hh le_rfl hk) with ha|⟨hp,l,hl⟩
  · exact ha
  have hi' : i.2 ∈ span S r := basic hi he
  have hv' : l • x ∈ span S r := by
    simpa only [sub_sub_cancel] using (span S r).sub_mem
      ((span S r).zsmul_mem hi' k) (move Set.sdiff_subset le_rfl hl)
  rw [h _ hr hp l hv',sub_zero] at hl
  exact hl

theorem chain_mem {c : Set (Set (B × D))}
    (hc : IsChain (· ⊆ ·) c) {U : Set (B × D)} (hu : U ∈ c) (P : Set (B × D))
    (h : x ∈ span ((⋃₀ c) ∩ P) p) :
    ∃ T ∈ c, U ⊆ T ∧ x ∈ span (T ∩ P) p := by
  induction h using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨b,⟨⟨T,hT,ht⟩,hp⟩,hb⟩ := hx
    rcases hc.total hu hT with h|h
    · exact ⟨T,hT,h,basic ⟨ht,hp⟩ hb⟩
    exact ⟨U,hu,Set.Subset.refl _,basic ⟨h ht,hp⟩ hb⟩
  | zero => exact ⟨U,hu,Set.Subset.refl _,(span _ _).zero_mem⟩
  | neg _ _ ih =>
    obtain ⟨T,hT,ht,hh⟩ := ih
    exact ⟨T,hT,ht,(span _ _).neg_mem hh⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨T,hT,ht,ha⟩ := ih
    obtain ⟨W,hW,hw,hb⟩ := jh
    rcases hc.total hT hW with h|h
    · exact ⟨W,hW,hw,(span _ _).add_mem
        (move (Set.inter_subset_inter_left P h) le_rfl ha) hb⟩
    exact ⟨T,hT,ht,(span _ _).add_mem ha (move (Set.inter_subset_inter_left P h) le_rfl hb)⟩

theorem independent_union {c : Set (Set (B × D))}
    (hc : IsChain (· ⊆ ·) c) (h : ∀ T ∈ c, Indep T) : Indep (⋃₀ c) := by
  rintro i ⟨U,hU,hi⟩ r hr he k hk
  obtain ⟨T,hT,ht,hh⟩ := chain_mem hc hU {i}ᶜ hk
  exact h T hT i (ht hi) r hr he k hh

end IU1639.NamedGroup.Middle
