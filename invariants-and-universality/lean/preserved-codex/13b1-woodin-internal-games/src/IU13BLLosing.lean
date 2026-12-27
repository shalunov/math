import IU13BLPlays
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {F d P W I A D R S x y a b e u v i j Q H f z k T C : M.obj}

def Stops (M : ZFCModel.{u}) (e : M.obj) :=
  ∃ n, M.mem n M.omega ∧ ∀ j, M.mem j e → ¬ M.mem n j

theorem reverse_complement (a : M.sub A P) (c : complement M P A D) :
    complement M P D A := by
  intro x
  rw [c]
  exact ⟨fun h => ⟨a _ h,fun p => p.2 h⟩,fun h => Classical.byContradiction fun n =>
    h.2 ⟨h.1,n⟩⟩

theorem output_reals (h : output M M.omega e u v a b) : real M a ∧ real M b := by
  obtain ⟨_,_,i,j⟩ := h
  exact ⟨(M.laws.power_spec _ _).mpr i.1,(M.laws.power_spec _ _).mpr j.1⟩

theorem lose_iff (p : M.Product (M.power M.omega) (M.power M.omega) P)
    (cd : complement M P A D) (he : real M e) :
    ¬winII M M.omega I A x e u v ↔ Stops M e ∨ winII M M.omega I D x e u v := by
  have neg (a b) (q : output M M.omega e u v a b) : M.atPair D a b ↔ ¬M.atPair A a b :=
    (cd _).trans (and_iff_right ((p _).mpr ⟨a,b,(output_reals q).1,(output_reals q).2,rfl⟩))
  constructor
  · intro no
    by_cases h : ∃ a b, output M M.omega e u v a b
    · obtain ⟨a,b,q⟩ := h
      refine .inr ⟨a,b,q,?_⟩
      rw [neg a b q]
      have n : ¬(M.mem x I ↔ M.atPair A a b) := fun z => no ⟨_,_,q,z⟩
      constructor
      · exact fun i j => n ⟨fun _ => j,fun _ => i⟩
      · exact fun j => Classical.byContradiction fun k =>
          n ⟨fun a => (k a).elim,fun a => (j a).elim⟩
    exact .inl ((no_output_iff he u v).mp h)
  · rintro (s|⟨a,b,q,y⟩) ⟨a',b',q',z⟩
    · exact (no_output_iff he u v).mpr s ⟨_,_,q'⟩
    obtain ⟨rfl,rfl⟩ := output_unique he q q'
    rw [neg a b q] at y
    have h := z.symm.trans y
    exact (Classical.em (M.atPair A a b)).elim (fun a => h.mp a a) fun b => b (h.mpr b)

end IU13B.ModelBT.Wadge.Projective
