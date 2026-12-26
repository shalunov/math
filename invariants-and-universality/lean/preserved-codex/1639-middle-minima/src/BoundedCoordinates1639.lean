import PurePieces1639

/-! Bounded charts have dense cyclic bases. Coordinates active on a
piece remain independent simultaneously on every smaller positive piece. -/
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
def Total (A : B → AddSubgroup D) (S : Set (B × D)) : Prop :=
  ∀ r, ⊥ < r → ∀ y ∈ A r, ∃ s, ⊥ < s ∧ s ≤ r ∧ y ∈ span S s

theorem max_pure (A : B → AddSubgroup D) :
    ∃ S, Maximal (fun S => Legal A S ∧ Indep S ∧ Pure A S) S := by
  obtain ⟨S,-,h⟩ := zorn_subset_nonempty {S | Legal A S ∧ Indep S ∧ Pure A S} (by
    intro c hc hch hn
    exact ⟨⋃₀ c,⟨fun i hi => by
      obtain ⟨T,hT,ht⟩ := hi
      exact (hc hT).1 i ht,independent_union hch (fun _ ht => (hc ht).2.1),
      pure_union hch hn (fun _ ht => (hc ht).2.2)⟩,fun _ ht => Set.subset_sUnion_of_mem ht⟩)
    ∅ ⟨fun _ hi => hi.elim,fun _ hi => hi.elim,by
      intro r hr y _ z hz
      have he : span (∅ : Set (B × D)) r ≤ ⊥ := span_le (fun _ _ h => h.elim)
      exact ⟨r,hr,le_rfl,0,(span _ _).zero_mem,
        (AddSubgroup.mem_bot.mp (he hz)).trans (smul_zero _).symm⟩⟩
  exact ⟨S,h⟩

theorem shift_order (hu : y ∈ span S q) : ord S q (x-y) = ord S q x := by
  have hv : QuotientAddGroup.mk' (span S q) y = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hu
  rw [ord,ord,map_sub,hv,sub_zero]

theorem bounded_coordinates (ha : Antitone A) {N : ℕ} (hn : 0 < N)
    (he : ∀ q, ∀ x ∈ A q, N • x = 0) :
    ∃ S : Set (B × D), Legal A S ∧ Indep S ∧ Total A S := by
  classical
  obtain ⟨S,hS⟩ := max_pure A
  obtain ⟨hl,hi,hp⟩ := hS.1
  refine ⟨S,hl,hi,fun p hpos x hx => ?_⟩
  by_contra h
  obtain ⟨q,hq,hqp,hf⟩ := stabilize S hpos x
  have hx' : Attains A S p (ord S q x) := ⟨q,hq,hqp,x,ha hqp hx,hf⟩
  have hx2 : 1 < ord S q x := lt_of_le_of_ne (hx'.bound hn he).1 (fun e =>
    h ⟨q,hq,hqp,rel_one.mp e.symm⟩)
  let d := Nat.findGreatest (Attains A S p) N
  have hd : Attains A S p d := Nat.findGreatest_spec (hx'.bound hn he).2 hx'
  have hmax : ∀ j, Attains A S p j → j ≤ d :=
    fun _ hj => le_of_not_gt fun e => Nat.findGreatest_is_greatest e (hj.bound hn he).2 hj
  have hd2 := hx2.trans_le (hmax _ hx')
  obtain ⟨r,hr,hrp,y,hy,hy'⟩ := hd
  have hy'' : (d : ℤ) • y ∈ span S r := rel.mp (by rw [hy' _ hr le_rfl])
  obtain ⟨s,hs,hsr,u,hu,hu'⟩ := hp _ hr _ hy _ hy''
  have hs' : y-u ∈ A s := (A s).sub_mem (ha hsr hy) (hl.sub ha hu)
  have hyu : Fixed S s (y-u) d := fun _ hb hbs =>
    (shift_order (smaller hbs hu)).trans (hy' _ hb (hbs.trans hsr))
  have h₀ : (d : ℤ) • (y-u) = 0 := by rw [smul_sub,hu',sub_self]
  have h₁ : Indep (insert (s,y-u) S) := by
    apply independent_insert hi
    intro b hb hbs k hk
    have hdvd := rel.mpr hk
    rw [hyu _ hb hbs] at hdvd
    obtain ⟨l,rfl⟩ := hdvd
    rw [mul_comm,mul_smul,h₀,smul_zero]
  have h₂ : Pure A (insert (s,y-u) S) := pure_add ha hp hs' (by omega) hyu
    (fun _ hb hbs _ hh => ceiling ha hn he hmax hy hy' hr hrp hb (hbs.trans hsr) hh)
  have h₃ : Legal A (insert (s,y-u) S) := by
    rintro i (rfl|ht)
    · exact ⟨hs,hs'⟩
    exact hl i ht
  have hm : (s,y-u) ∈ S := hS.2 (show Legal _ _ ∧ _ from ⟨h₃,h₁,h₂⟩)
    (Set.subset_insert _ _) (Set.mem_insert _ _)
  exact hd2.ne ((rel_one.mpr (basic hm le_rfl)).symm.trans (hyu s hs le_rfl))

end IU1639.NamedGroup.Middle
