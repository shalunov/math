import IU13BRankCalibration

/-! If a well-ordered set is uncountable in M, its first aleph-one
entries are enumerated by a strictly increasing internal map. The
largest compatible labeling is supplied by InternalOrder16410. -/
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {F d W P t b a e s n i j k x y f g h u v α β γ : M.obj}
variable {A B C D E H I J K L R S T U V X Y Z : M.obj}
namespace Height
variable {G O Q r l p z : M.obj}

theorem full_labels (w : M.WellOrder D R) (large : ¬M.AtMost D M.omega)
    (h : M.Labeling D R M.omegaOne A g)
    (maxi : ∀ d f, M.Labeling D R M.omegaOne d f → M.sub d A) :
    M.Onto g A M.omegaOne := by
  intro β b
  apply Classical.byContradiction
  intro absent
  obtain ⟨B,q⟩ := M.cut M.omegaOne (M.env g)
    (fun u => ¬∃ x, M.atPair (u 1) x (u 0)) (by int16410)
  change ∀ i, M.mem i B ↔ M.mem i M.omegaOne ∧ ¬∃ x, M.atPair g x i at q
  have m := h.2.1
  have ne := (q β).mpr ⟨b,fun ⟨x,k⟩ => absent ⟨x,(pair_domain m k).1,map_at m k⟩⟩
  obtain ⟨i,hi,least⟩ := M.laws.foundation _ (nonempty_set ne)
  obtain ⟨u,fresh⟩ := (q _).mp hi
  have bounded : M.Map g A i := by
    refine ⟨m.1,?_⟩
    intro x hx
    obtain ⟨t,p⟩ := m.2 _ hx
    refine ⟨?_,p⟩
    rcases (first M).1.1.2.2 _ _ t u with e|e|e
    · exact (fresh ⟨x,e ▸ p⟩).elim
    · exact e
    · obtain ⟨y,_,k⟩ := (h.2.2 _ _ p).2 _ e
      exact (fresh ⟨y,k⟩).elim
  have small := trans (show M.AtMost A i from ⟨_,bounded,h.inj w⟩) (below_one u)
  obtain ⟨T,t⟩ := M.cut D (M.env A)
    (fun s => ¬M.mem (s 0) (s 1)) (by int16410)
  change ∀ x, M.mem x T ↔ M.mem x D ∧ ¬M.mem x A at t
  obtain ⟨x,hx,firstMissing⟩ := w.least T (fun _ p => ((t _).mp p).1) (by
    apply Classical.byContradiction
    intro miss
    exact large (trans (sub_bound (fun x hx => Classical.byContradiction fun n =>
      miss ⟨x,(t _).mpr ⟨hx,n⟩⟩)) small))
  obtain ⟨xd,xa⟩ := (t _).mp hx
  have before (y) (hy : M.mem y D) : M.atPair R y x ↔ M.mem y A := by
    constructor
    · exact fun a => Classical.byContradiction fun v =>
        firstMissing y ((t _).mpr ⟨hy,v⟩) a
    · intro z
      rcases w.trich _ _ hy xd with e|e|e
      · exact (xa (e ▸ z)).elim
      · exact e
      · exact (xa ((h.2.2 _ _ (m.2 _ z).2).1 _ xd e).1).elim
  let C := M.adjoin A x
  have add := M.adjoin_iff A x
  change ∀ y, M.mem y C ↔ M.mem y A ∨ y = x at add
  obtain ⟨F,j⟩ := M.relate C M.omegaOne (push g (push x (M.env i)))
    (fun s => M.atPair (s 2) (s 0) (s 1) ∨ (s 0 = s 3 ∧ s 1 = s 4)) (by int16410)
  change M.Rel C M.omegaOne F (fun y k => M.atPair g y k ∨ (y = x ∧ k = i)) at j
  obtain ⟨f,_⟩ := j.map (fun y hy => by
    rcases (add _).mp hy with v|rfl
    · refine ⟨_,(m.2 _ v).1,.inl (m.2 _ v).2,?_⟩
      rintro _ _ (p|⟨rfl,_⟩)
      · exact (map_at m p).symm
      · exact (xa v).elim
    · refine ⟨_,u,.inr ⟨rfl,rfl⟩,?_⟩
      rintro _ _ (k|z)
      · exact (xa (pair_domain m k).1).elim
      · exact z.2)
  have old {y k} (l : M.atPair g y k) : M.atPair F y k :=
    (j.2 _ _ ((add _).mpr (.inl (pair_domain m l).1)) (pair_domain m l).2).mpr (.inl l)
  have sub : M.sub C D := fun y v => ((add _).mp v).elim (h.1 _) (fun e => e.symm ▸ xd)
  apply xa
  refine maxi C F ⟨sub,f,?_⟩ x ((add _).mpr (.inr rfl))
  intro y k p
  obtain ⟨v,l⟩ := pair_domain f p
  rcases (j.2 _ _ v l).mp p with z|⟨rfl,rfl⟩
  · obtain ⟨a,b⟩ := h.2.2 _ _ z
    constructor
    · intro z hz lt
      obtain ⟨kz,n⟩ := a _ hz lt
      refine ⟨(add _).mpr (.inl kz),?_⟩
      intro w
      apply n
      exact ((map_at f (old (m.2 _ kz).2)).symm.trans (map_at f w)) ▸ (m.2 _ kz).2
    · intro z hz
      obtain ⟨y,e,r⟩ := b _ hz
      exact ⟨_,e,old r⟩
  · constructor
    · intro y hy ry
      have b := (before _ hy).mp ry
      refine ⟨(add _).mpr (.inl b),?_⟩
      intro p
      exact fresh ⟨_,((map_at f (old (m.2 _ b).2)).symm.trans (map_at f p)) ▸ (m.2 _ b).2⟩
    · intro z hz
      obtain ⟨v,l⟩ : ∃ v, M.atPair g v z := Classical.byContradiction fun n =>
        least z hz ((q _).mpr ⟨(first M).1.1.1 _ u _ hz,n⟩)
      have a := (pair_domain m l).1
      exact ⟨_,(before _ (h.1 _ a)).mpr a,old l⟩

end Height
end IU13B.ModelBT.Wadge.Rank
