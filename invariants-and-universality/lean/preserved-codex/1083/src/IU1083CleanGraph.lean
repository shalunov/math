import IU1083CleanSyntax

/-! Partial solutions agree on overlaps. This allows one ground collection
at the children of a name, even for a tag relation with many values. -/
noncomputable section
namespace IU1083.FO.Clean
open IU1082 IUActualGroundForcing ZFSet
variable {M C E F H Y a b d : Z}

theorem unique (t : M.IsTransitive) (f : Sol M C E F) (g : Sol M C E H)
    (a b d : Z) (_ha : a ∈ M) (hb : b ∈ M) (hd : d ∈ M)
    (u : Fact M C E F a b) (v : Fact M C E H a d) : b = d := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    have h := t.mem_trans hz hb
    obtain ⟨x,hx,p,hp,y,hy,q,hq,k,l,j,rfl⟩ := (u.2 z h).mp hz
    obtain ⟨w,hw,i⟩ := v.1 x hx ⟨p,hp,k⟩
    have e := unique t f g x y w hx hy hw (f x hx y hy l) (g x hx w hw i)
    exact (v.2 _ h).mpr ⟨x,hx,p,hp,y,hy,q,hq,k,e.symm ▸ i,j,rfl⟩
  · intro hz
    have h := t.mem_trans hz hd
    obtain ⟨x,hx,p,hp,y,hy,q,hq,k,l,j,rfl⟩ := (v.2 z h).mp hz
    obtain ⟨w,hw,i⟩ := u.1 x hx ⟨p,hp,k⟩
    have e := unique t f g x w y hx hw hy (f x hx w hw i) (g x hx y hy l)
    exact (u.2 _ h).mpr ⟨x,hx,p,hp,y,hy,q,hq,k,e ▸ i,j,rfl⟩
termination_by a.rank
decreasing_by all_goals exact child_rank k

theorem enlarge (r : Fact M C E F a b) (s : F ⊆ H)
    (k : ∀ x ∈ M, ∀ y ∈ M, Compute.child C a x → pair x y ∈ H → pair x y ∈ F) :
    Fact M C E H a b := by
  constructor
  · intro x hx p
    obtain ⟨y,hy,e⟩ := r.1 x hx p
    exact ⟨y,hy,s e⟩
  · intro z hz
    rw [r.2 _ hz]
    exact ⟨fun ⟨x,hx,p,hp,y,hy,q,hq,h,l,j,e⟩ =>
      ⟨x,hx,p,hp,y,hy,q,hq,h,s l,j,e⟩,
      fun ⟨x,hx,p,hp,y,hy,q,hq,h,l,j,e⟩ =>
      ⟨x,hx,p,hp,y,hy,q,hq,h,k x hx y hy ⟨p,hp,h⟩ l,j,e⟩⟩

theorem merge (t : M.IsTransitive) (h : ∀ F ∈ Y, Sol M C E F) :
    Sol M C E (sUnion Y) := by
  intro a ha b hb l
  obtain ⟨F,hf,j⟩ := mem_sUnion.mp l
  have r := h F hf a ha b hb j
  apply enlarge r (fun _ e => mem_sUnion.mpr ⟨_,hf,e⟩)
  intro x hx y hy k e
  obtain ⟨H,hh,w⟩ := mem_sUnion.mp e
  obtain ⟨v,hv,i⟩ := r.1 x hx k
  exact unique t (h F hf) (h H hh) x v y hx hv hy
    (h F hf x hx v hv i) (h H hh x hx y hy w) ▸ i

theorem attach (t : M.IsTransitive) (h : Sol M C E F) (r : Fact M C E F a b) :
    Sol M C E (insert (pair a b) F) := by
  intro x hx y hy k
  have v : Fact M C E F x y := by
    rcases mem_insert_iff.mp k with e|e
    · obtain ⟨rfl,rfl⟩ := pair_inj.mp e
      exact r
    exact h x hx y hy e
  apply enlarge v (fun _ e => mem_insert_of_mem _ e)
  intro u hu w hw l e
  rcases mem_insert_iff.mp e with e|e
  · obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨z,hz,j⟩ := v.1 u hu l
    exact unique t h h u z w hu hz hw (h u hu z hz j) r ▸ j
  exact e

theorem solve : ∀ᶠ M in finiteZFC, Base M → ∀ E ∈ M, ∀ a ∈ M, ∃ F ∈ M, Done M words E a F := by
  filter_upwards [basic,ground,collect,evaluate] with M t g c s B E he a
  induction a using (InvImage.wf (fun x : Z => x.rank) wellFounded_lt).induction with
  | h a ih =>
    intro ha
    obtain ⟨Y,hy,r,k⟩ := c B E he _ (FO.child_mem ha g)
    have hf := g.sUnion hy
    obtain ⟨b,hb,q⟩ := s B E he _ hf a ha
    have d : Fact M words E (sUnion Y) a b := by
      refine ⟨?_,q⟩
      rintro u hu ⟨p,_,e⟩
      obtain ⟨F,hF,_,v,hv,i⟩ := k _ (child_bound e) (ih u (child_rank e) hu)
      exact ⟨v,hv,mem_sUnion.mpr ⟨_,hF,i⟩⟩
    exact ⟨_,insert_mem g (g.pair ha hb) hf,attach t.trans (merge t.trans r) d,
      b,hb,mem_insert _ _⟩

end IU1083.FO.Clean
