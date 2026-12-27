import IU13B1Transfer
import IU13B1Lift

/-! Every function on a shorter ordinal in the actual extension has
bounded range in the image of the ground second uncountable. -/
namespace IU13B1.Names
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)

theorem function_bound (e : Inclusion M (extension A g)) (same : ∀ x, e.j x = check A g x)
    (o : OrderOn M A.carrier A.edges) (cc : Bank13B2.chain M A.carrier A.edges)
    (hg : Meets M A.carrier A.edges (fun p => p ∈ G))
    {D f : (extension A g).obj} (hd : (extension A g).mem D (e.j M.omegaTwo))
    (m : (extension A g).Map f D (e.j M.omegaTwo)) :
    ∃ b, (extension A g).mem b (e.j M.omegaTwo) ∧
      ∀ i, (extension A g).mem i D → (extension A g).mem ((extension A g).app f i) b := by
  obtain ⟨d,d₂,rfl⟩ := (e.members _ _).mp hd
  obtain ⟨B,r,s⟩ := bound_rows A g o cc hg f
  have h := M.laws.omegaTwo_spec.1.1
  obtain ⟨R,t⟩ := M.relate d M.omegaTwo (M.env B)
    (fun v => M.atPair (v 2) (v 0) (v 1)) (by int16410)
  change M.Rel d M.omegaTwo R (M.atPair B) at t
  obtain ⟨u,v,w⟩ := select t (fun i hi => ⟨_,r.2 _ (h.1 _ d₂ _ hi)⟩)
  obtain ⟨b,hb,l⟩ := bounded_map (ordinal_small d₂) v
  refine ⟨_,(e.mem _ _).mpr hb,?_⟩
  intro j hj
  obtain ⟨i,hi,rfl⟩ := (e.members _ _).mp hj
  have img := m.2 _ hj
  rw [same M.omegaTwo,same i] at img
  obtain ⟨x,xB,p⟩ := s i (h.1 _ d₂ _ hi) ⟨_,img⟩
  rw [map_at r (w _ hi)] at xB
  rw [← same i,← same x] at p
  rw [map_at m p,e.mem]
  exact h.2.1 _ hb _ (l _ hi) _ xB

theorem preserved_card (e : Inclusion M (extension A g)) (same : ∀ x, e.j x = check A g x)
    (o : OrderOn M A.carrier A.edges) (cc : Bank13B2.chain M A.carrier A.edges)
    (hg : Meets M A.carrier A.edges (fun p => p ∈ G)) :
    (extension A g).Card (e.j M.omegaTwo) := by
  refine ⟨Large.ord_image e M.laws.omegaTwo_spec.1.1,?_⟩
  rintro d hd ⟨f,m,_,onto⟩
  obtain ⟨b,hb,l⟩ := function_bound A g e same o cc hg hd m
  obtain ⟨i,hi,t⟩ := onto b hb
  have q := l _ hi
  rw [t] at q
  exact not_self _ _ q

end IU13B1.Names
