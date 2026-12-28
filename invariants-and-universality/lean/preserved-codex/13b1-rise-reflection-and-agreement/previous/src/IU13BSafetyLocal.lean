import IU13BSafetyWalk

namespace IU13B.ModelBT.Wadge.Safety
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {D E F G H I J R S T U A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1600000

theorem Walk.at_step (a : Walk M M.omega M.empty Y p f g x b) (hi : M.mem i M.omega) :
    Update M f g x i (M.app b i) (M.app b (M.succ i)) := by
  obtain ⟨_,q,w,rfl,u,v,t⟩ := a.2.2 i hi
  rwa [map_at a.1 u,map_at a.1 v]

theorem Walk.path (a : Walk M M.omega M.empty Y p f g x b) (sub : M.sub Y D)
    (mf : M.Map f Y Y) (mg : M.Map g Y Y)
    (policy : ∀ p, M.mem p Y → M.atPair L p (M.app f p) ∧ M.atPair R p (M.app g p)) :
    Path M D L R p x b := by
  refine ⟨⟨a.1.1,fun _ q => ⟨sub _ (a.1.2 _ q).1,(a.1.2 _ q).2⟩⟩,map_at a.1 a.2.1,?_⟩
  intro j hj
  have u := policy _ (a.1.2 _ hj).1
  rcases a.at_step hj with ⟨s,t⟩|⟨s,t⟩
  · exact .inl ⟨s,map_at mg t ▸ u.2⟩
  exact .inr ⟨s,map_at mf t ▸ u.1⟩

theorem walk_local (mf : M.Map f Y Y) (mg : M.Map g Y Y)
    (a : Walk M M.omega M.empty Y p f g x b) (d : Walk M M.omega M.empty Y p f g y c)
    (hn : M.mem n M.omega) (e : same M n x y) : M.app b n = M.app c n := by
  obtain ⟨B,h⟩ := M.cut (M.succ n) (push b (M.env c))
    (fun s => ∃ z w, M.atPair (s 1) (s 0) z ∧ M.atPair (s 2) (s 0) w ∧ ¬z = w) (by int16410)
  change ∀ i, M.mem i B ↔ M.mem i (M.succ n) ∧
    ∃ z w, M.atPair b i z ∧ M.atPair c i w ∧ ¬z = w at h
  apply Classical.byContradiction
  intro bad
  have m := (h n).mpr ⟨(M.mem_succ _ _).mpr (.inr rfl),_,_,(a.1.2 _ hn).2,(d.1.2 _ hn).2,bad⟩
  obtain ⟨i,hi,l⟩ := M.laws.foundation B (nonempty_set m)
  obtain ⟨i',z,w,t,u,v⟩ := (h i).mp hi
  apply v
  rw [←map_at a.1 t,←map_at d.1 u]
  rcases M.pred _ (pair_domain a.1 t).1 with rfl|⟨j,hj,rfl⟩
  · exact (map_at a.1 a.2.1).trans (map_at d.1 d.2.1).symm
  have jn : M.mem j n := by
    have s := (M.mem_succ j j).mpr (.inr rfl)
    rcases (M.mem_succ _ _).mp i' with r|r
    · exact M.omega_ord.2.1 _ hn _ r _ s
    exact r ▸ s
  have eq : M.app b j = M.app c j := Classical.byContradiction fun ne =>
    l j ((M.mem_succ _ _).mpr (.inr rfl))
      ((h _).mpr ⟨(M.mem_succ _ _).mpr (.inl jn),_,_,(a.1.2 _ hj).2,(d.1.2 _ hj).2,ne⟩)
  have q := a.at_step hj
  unfold Update at q
  rw [eq,e _ jn] at q
  rcases q with ⟨h₁,r⟩|⟨h₁,r⟩ <;> rcases d.at_step hj with ⟨h₂,s⟩|⟨h₂,s⟩
  · exact (map_at mg r).symm.trans (map_at mg s)
  · exact (h₂ h₁).elim
  · exact (h₁ h₂).elim
  exact (map_at mf r).symm.trans (map_at mf s)

end IU13B.ModelBT.Wadge.Safety
