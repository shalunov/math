import HeightCut1794

/-! Use a maximum among the finitely many old indices at a site, so the argument does not require preservation of smaller cardinals. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

open IU1632
variable {I : Type (u+1)} [Nontrivial I] {X : I → Type (u+1)} {s₀ : Spaces.{u}}

omit [Nontrivial I] in
theorem OrdinalDomain.finite_max [Nonempty I] [Finite I] (o : OrdinalDomain K)
    (f : I → Obj.{u}) (h : ∀ i, f i ∈ K) : ∃ j, ∀ i, Weak (f i) (f j) := by
  classical
  let := Fintype.ofFinite I
  suffices ∀ s : Finset I, ∃ j, ∀ i ∈ s, Weak (f i) (f j) by
    simpa only [Finset.mem_univ,true_implies] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary I,fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert i s _ ih =>
    obtain ⟨j,u⟩ := ih
    rcases o.linear _ (h i) _ (h j) with t|t|t
    · exact ⟨j,fun x hx => (Finset.mem_insert.mp hx).elim (fun e => e.symm ▸ Or.inl t) (u x)⟩
    · exact ⟨j,fun x hx => (Finset.mem_insert.mp hx).elim (fun e => e.symm ▸ Or.inr t) (u x)⟩
    · refine ⟨i,fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl|r
      · exact .inr (.refl _)
      exact .inl ((u _ r).elim (fun a => (o.element (h i)).trans t a)
        (fun e => (PSet.Mem.congr_left e).mpr t))

set_option maxHeartbeats 1700000 in
theorem Ground.high_slice [Finite I] (d : Ground V) (s : SingularData V K M)
    (hi : keys I ∈ V) (ht : keys (TaggedFace X) ∈ V)
    (hx : keys (sites X) ∈ V) (he : faceEdges X ∈ V)
    (hw : W ∈ V) (unb : Undominated V M W X)
    (hz : Z ∈ V) (fn : SetFunction (keys (TaggedFace X)) K Z) :
    ∃ i ∈ K, HighSlice K M Z W i X := by
  by_contra bad
  have hk := s.ground
  have hm := d.trans hk s.short
  let m := LocalBound K M (keys I) (keys (TaggedFace X)) (faceEdges X) Z W (keys (sites X))
  have fm : Binary V m := by unfold Binary m LocalBound WeakSite tag3; ground_formula
  have ex : Compatible m := by
    intro x y z w ex ey h
    simpa only [m,LocalBound,PSet.Mem.congr_left (pairSet_congr ex (.refl _)),
      PSet.Mem.congr_left ey] using h
  obtain ⟨F,hf,_,r⟩ := d.relation ht hm m fm ex
  have all (z) (h : z ∈ keys (TaggedFace X)) : ∃ y ∈ M, pairSet z y ∈ F := by
    obtain ⟨_,hy,t⟩ := s.local_bound fn bad h
    exact ⟨_,hy,(r _ h _ hy).mpr t⟩
  obtain ⟨_,ha,u,sub⟩ := d.first_values ht hm (s.ordinal.element s.short) hf all
  obtain ⟨x,y,hy,t,p⟩ := unb _ ha u
  choose a h₁ h₂ using fun j => (fn.2 _ ((keys_enum _).inside (tag X x j))).1
  obtain ⟨j,max'⟩ := s.ordinal.finite_max a h₁
  obtain ⟨_,by',e'⟩ := p j
  have bM := (s.ordinal.element s.short).trans hy by'
  have mem := (keys_enum _).inside (tag X x j)
  obtain ⟨_,hb,l,c⟩ := (r _ mem _ bM).mp (sub _ e')
  have eq := (fn.2 _ mem).2 _ (h₁ j) _ hb (h₂ j) l
  exact c _ ((keys_enum _).inside _) _ hy t ((weak_iff x).mpr fun i =>
    ⟨_,h₁ i,h₂ i,(max' i).move (.refl _) eq⟩) by'

end IU1794.Extension.Internal.Ordinary.Total
end
