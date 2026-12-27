import IU13BRankUpWord

/-! Separation in the receiving model, using the image of the
singleton rank table and an arbitrary sequence b there. Every
element of this set is a ground rank of a genuine node on b. -/
namespace IU13B.ModelBT.Wadge.Rank.Height
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B.ModelBT.Line.Lz
variable {M E : ZFCModel.{0}} (e : Inclusion M E)
variable {F d W x A s u n m β J v : M.obj} {b α : E.obj}

theorem rank_set (t : ranks M A d β J v) (h : M.mem x A) (b : E.obj) :
    ∃ C, ∀ α, E.mem α C ↔ ∃ s, present M d x s ∧ E.sub (e.j s) b ∧
      e.j (value M v x s) = α := by
  obtain ⟨C,q⟩ := E.cut (e.j β) (push b (push (e.j x) (E.env (e.j v))))
    (fun a => ∃ s z, E.sub s (a 1) ∧ z = E.ordered (a 2) s ∧ E.atPair (a 3) z (a 0))
    (by sets16410)
  change ∀ α, E.mem α C ↔ E.mem α (e.j β) ∧
    ∃ s z, E.sub s b ∧ z = E.ordered (e.j x) s ∧ E.atPair (e.j v) z α at q
  refine ⟨C,?_⟩
  intro α
  rw [q]
  constructor
  · rintro ⟨_,s,_,p,rfl,r⟩
    obtain ⟨a,ha,k⟩ := (e.members v _).mp r
    obtain ⟨j,u,rfl⟩ := t.map.1 _ ha
    obtain ⟨y,z,_,l,rfl⟩ := (t.domain _).mp u
    rw [e.ordered,e.ordered] at k
    obtain ⟨w,m⟩ := ordered_inj (M := E) k
    obtain ⟨x',rfl⟩ := ordered_inj (M := E) w
    have ey := e.inj _ _ x'
    subst y
    exact ⟨z,l,p,m⟩
  · rintro ⟨s,l,p,rfl⟩
    obtain ⟨a,r⟩ := t.map.2 _ ((t.domain _).mpr ⟨x,s,h,l,rfl⟩)
    exact ⟨(e.mem _ _).mpr a,_,_,p,e.ordered _ _,(e.graph _ _ _).mpr r⟩

theorem ranks.forbid (t : ranks M A d β J v) (h : M.mem x A)
    (w : words M F) (m : M.Map d F M.omega) (ww : words E (e.j F)) :
    ¬branch E E.omega (e.j d) (e.j x) := by
  rintro ⟨b,hb,p⟩
  obtain ⟨C,g⟩ := rank_set e t h b
  obtain ⟨s,_,l,u⟩ := old_prefix e w ww p M.laws.infinity.1.1
  have ne := nonempty_set ((g _).mpr ⟨s,l,u,rfl⟩)
  obtain ⟨α,hα,low⟩ := E.laws.foundation _ ne
  obtain ⟨a,r,y,rfl⟩ := (g _).mp hα
  have f : M.mem a F := by
    obtain ⟨_,q,_⟩ := r
    exact (pair_domain m q).1
  obtain ⟨n,hn,v⟩ := (w _).mp f
  obtain ⟨z,k,i,j⟩ := old_prefix e w ww p (M.laws.infinity.1.2 _ hn)
  have ch := prefix_child e hb hn v k y j
  have less := (t.equation _ _ h r _).mpr ⟨z,ch,i,.inl rfl⟩
  exact low _ ((e.mem _ _).mpr less) ((g _).mpr ⟨z,i,j,rfl⟩)

end IU13B.ModelBT.Wadge.Rank.Height
