import IU13B1Regular

namespace IU13B1.Names
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)

theorem checked_size {U V : ZFCModel.{0}} (e : Inclusion U V)
    {X Y : U.obj} (s : U.AtMost X Y) : V.AtMost (e.j X) (e.j Y) := by
  obtain ⟨f,m,i⟩ := s
  obtain ⟨R,h⟩ := V.relate (e.j X) (e.j Y) (V.env (e.j f))
    (fun t => V.atPair (t 2) (t 0) (t 1)) (by int16410)
  change V.Rel (e.j X) (e.j Y) R (V.atPair (e.j f)) at h
  apply disjoint_codes h
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := (e.members _ _).mp hx
    exact ⟨_,(e.mem _ _).mpr (m.2 _ ha).1,(e.graph _ _ _).mpr (m.2 _ ha).2⟩
  · intro x y z hx hy hz u v
    obtain ⟨a,ha,rfl⟩ := (e.members _ _).mp hx
    obtain ⟨b,hb,rfl⟩ := (e.members _ _).mp hy
    obtain ⟨c,_,rfl⟩ := (e.members _ _).mp hz
    exact congrArg _ (i _ _ ha hb ((map_at m ((e.graph _ _ _).mp u)).trans
      (map_at m ((e.graph _ _ _).mp v)).symm))

theorem second (e : Inclusion M (extension A g)) (same : ∀ x, e.j x = check A g x)
    (one : e.j M.omegaOne = (extension A g).omegaOne)
    (o : OrderOn M A.carrier A.edges) (cc : Bank13B2.chain M A.carrier A.edges)
    (hg : Meets M A.carrier A.edges (fun p => p ∈ G)) :
    e.j M.omegaTwo = (extension A g).omegaTwo := by
  have h := (extension A g).laws.omegaTwo_spec
  have l := (e.mem _ _).mpr M.laws.omegaTwo_spec.2.1
  rw [one] at l
  rcases h.2.2 _ (preserved_card A g e same o cc hg) l with v|v
  · exact v.symm
  · obtain ⟨a,ha,t⟩ := (e.members _ _).mp v
    have sm := checked_size e (ordinal_small ha)
    rw [t,one] at sm
    exact (smaller h.1 h.2.1 sm).elim

end IU13B1.Names
