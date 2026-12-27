import IU13BRankSequence

/-! Agreement on the set of distinct abscissas gives an actual
continuous graph with unboundedly many coincident ranks. The partial
graph, its domain, and all cardinal witnesses are objects of M. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}
namespace Height
variable {G O Q r l p z : M.obj}

theorem sequence.partial_map (s : sequence M d W X u v T G f g) :
    ∃ D j p, M.sub D X ∧ M.Equinum D M.omegaOne ∧
      M.Map j D M.omegaOne ∧ M.InjOn j D ∧ M.Map p D X ∧
      ∀ x, M.mem x D → M.app f (M.app j x) = x ∧ M.app g (M.app j x) = M.app p x := by
  obtain ⟨D,b⟩ := M.cut X (M.env f) (fun a => ∃ α, M.atPair (a 1) α (a 0)) (by int16410)
  change ∀ x, M.mem x D ↔ M.mem x X ∧ ∃ α, M.atPair f α x at b
  have sub : M.sub D X := fun _ h => ((b _).mp h).1
  have m : M.Map f M.omegaOne D := by
    refine ⟨s.left.1,?_⟩
    intro α hα
    obtain ⟨a,p⟩ := s.left.2 α hα
    exact ⟨(b _).mpr ⟨a,_,p⟩,p⟩
  have onto : M.Onto f M.omegaOne D := by
    intro x hx
    obtain ⟨_,α,i⟩ := (b _).mp hx
    exact ⟨α,(pair_domain m i).1,map_at m i⟩
  obtain ⟨j,u,k,l,h⟩ := inverse m s.distinct onto
  obtain ⟨p,z,q⟩ := compose_map u s.right
  refine ⟨D,j,p,sub,⟨j,u,k,l⟩,u,k,z,?_⟩
  intro x hx
  refine ⟨?_,(q _ hx).symm⟩
  obtain ⟨α,ha,rfl⟩ := onto _ hx
  rw [h _ ha]

theorem sequence.unbounded (s : sequence M d W X u v T G f g) (agree : Agreement M X r) :
    ∃ h, Continuous M X r h ∧ ∀ β, M.mem β M.omegaOne →
      ∃ α, M.mem α M.omegaOne ∧ M.mem β (M.app G α) ∧ M.app g α = M.app h (M.app f α) := by
  obtain ⟨D,j,p,sub,e,m,i,n,q⟩ := s.partial_map
  obtain ⟨h,Y,c,b,big⟩ := agree D sub e p n
  refine ⟨h,c,?_⟩
  intro β a
  apply Classical.byContradiction
  intro no
  have small (x) (hx : M.mem x Y) : ¬M.mem β (M.app j x) := by
    intro z
    obtain ⟨d,l⟩ := (b _).mp hx
    have y := (m.2 _ d).1
    obtain ⟨u,v⟩ := q _ d
    refine no ⟨_,y,?_,?_⟩
    · rcases s.index.lower y with w|w
      · exact w ▸ z
      · exact (first M).1.1.2.1 _ (s.index.1.2 _ y).1 _ w _ z
    · rw [u,v,l]
  have subY : M.sub Y D := fun _ k => ((b _).mp k).1
  obtain ⟨γ,hγ,t⟩ := larger (first M) a
  obtain ⟨J,v,l⟩ := restrict_map m subY
  have eq (x) (hx : M.mem x Y) : M.app J x = M.app j x := (map_at m (l _ (v.2 _ hx).2)).symm
  apply big
  refine trans (show M.AtMost Y γ from ⟨J,⟨v.1,?_⟩,?_⟩) (below_one hγ)
  · intro x hx
    refine ⟨?_,(v.2 _ hx).2⟩
    rw [eq _ hx]
    rcases (first M).1.1.2.2 _ _ (m.2 _ (subY _ hx)).1 a with k|k|k
    · exact k.symm ▸ t
    · exact (first M).1.1.2.1 _ hγ _ t _ k
    · exact (small _ hx k).elim
  · intro x y hx hy k
    rw [eq _ hx,eq _ hy] at k
    exact i _ _ (subY _ hx) (subY _ hy) k

end Height
end IU13B.ModelBT.Wadge.Rank
