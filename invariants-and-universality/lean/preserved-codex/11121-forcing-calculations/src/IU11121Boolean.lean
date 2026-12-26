import IU11121Sequence

/-! Actual Boolean events of a probability algebra in a membership model.
The filter evaluates complement, finite intersection and the supremum of
every increasing sequence coded by that model, even with nonstandard omega. -/
open IU16410 Set
namespace IU11121.Forcing
variable {M : Sets.{0}} {x b ν f p q a t : M.obj} {G : Set M.obj}

theorem agrees_sub (laws : M.ZFC) (pr : Probability M x b ν)
    (sub : M.sub p q) : Stronger M ν p q :=
  ⟨M.empty,fun _ => ⟨fun h => (laws.empty_spec _ h).elim,
    fun h => (h.2 (sub _ h.1)).elim⟩,pr.2.2.2.1⟩

theorem lift_event (laws : M.ZFC) (pr : Probability M x b ν)
    (h : Generic (randomOrder laws pr) G) (hp : p ∈ G)
    (mq : M.mem q b) (le : Stronger M ν p q) : q ∈ G := by
  have pv : Positive M b ν p := h.valid p hp
  have pos : M.app ν q ≠ M.empty := by
    intro z
    apply pv.2
    apply split_null laws pr pv.1 mq z
    intro u _ du
    obtain ⟨v,dv,zv⟩ := le
    exact (laws.ext u v fun t => (du t).trans (dv t).symm).symm ▸ zv
  exact h.weaker _ hp _ ⟨pv,⟨mq,pos⟩,le⟩

theorem filter_cap (laws : M.ZFC) (pr : Probability M x b ν)
    (h : Generic (randomOrder laws pr) G) (mp : M.mem p b)
    (mq : M.mem q b) (i : Intersection M p q a) : a ∈ G ↔ p ∈ G ∧ q ∈ G := by
  constructor
  · intro ha
    exact ⟨lift_event laws pr h ha mp (agrees_sub laws pr (fun z hz => ((i z).mp hz).1)),
      lift_event laws pr h ha mq (agrees_sub laws pr (fun z hz => ((i z).mp hz).2))⟩
  · rintro ⟨hp,hq⟩
    obtain ⟨r,hr,rp,rq⟩ := h.directed _ hp _ hq
    have mr : Positive M b ν r := h.valid _ hr
    obtain ⟨u,du,zu⟩ := (show Stronger M ν r p from rp.2.2)
    obtain ⟨v,dv,zv⟩ := (show Stronger M ν r q from rq.2.2)
    have ma := cap_event laws pr.1 mp mq i
    apply lift_event laws pr h hr ma
    obtain ⟨w,dw⟩ := difference laws r a
    refine ⟨w,dw,?_⟩
    have diff := pr.1.2.2.1
    apply split_null laws pr (diff _ _ _ mr.1 ma dw) (diff _ _ _ mr.1 mp du) zu
    intro y my dy
    apply split_null laws pr my (diff _ _ _ mr.1 mq dv) zv
    intro z _ dz
    have emp : z = M.empty := by
      apply laws.ext
      intro t
      refine ⟨?_,fun m => (laws.empty_spec _ m).elim⟩
      intro m
      have s := (dz t).mp m
      have l := (dy t).mp s.1
      have e := (dw t).mp l.1
      have pt := Classical.byContradiction fun n => l.2 ((du t).mpr ⟨e.1,n⟩)
      have qt := Classical.byContradiction fun n => s.2 ((dv t).mpr ⟨e.1,n⟩)
      exact (e.2 ((i t).mpr ⟨pt,qt⟩)).elim
    exact emp.symm ▸ pr.2.2.2.1

theorem filter_complement (laws : M.ZFC) (pr : Probability M x b ν)
    (h : Generic (randomOrder laws pr) G) (ma : M.mem a b)
    (comp : Diff M x a t) : t ∈ G ↔ a ∉ G := by
  have mt := pr.1.2.2.1 _ _ _ pr.1.2.1 ma comp
  constructor
  · intro ht ha
    have cap : Intersection M a t M.empty := fun z =>
      ⟨fun m => (laws.empty_spec _ m).elim,fun m => (((comp z).mp m.2).2 m.1).elim⟩
    have f : Positive M b ν M.empty := h.valid _ ((filter_cap laws pr h ma mt cap).mpr ⟨ha,ht⟩)
    exact f.2 pr.2.2.2.1
  · intro hn
    obtain ⟨r,hr,d⟩ := h.ground (M.power a)
    have vr : Positive M b ν r := h.valid _ hr
    have sr := (laws.power_spec x r).mp (pr.1.1 _ vr.1)
    rcases d with sub|no
    · exact (hn (lift_event laws pr h hr ma
        (agrees_sub laws pr ((laws.power_spec _ _).mp sub)))).elim
    apply lift_event laws pr h hr mt
    obtain ⟨z,dz⟩ := difference laws r t
    refine ⟨z,dz,?_⟩
    by_contra pos
    have mz := pr.1.2.2.1 _ _ _ vr.1 mt dz
    have sz : M.sub z r := fun w hw => ((dz w).mp hw).1
    apply no z ⟨⟨mz,pos⟩,vr,agrees_sub laws pr sz⟩
    apply (laws.power_spec _ _).mpr
    intro y hy
    exact Classical.byContradiction fun n =>
      ((dz _).mp hy).2 ((comp _).mpr ⟨sr _ (sz _ hy),n⟩)

theorem filter_limit (laws : M.ZFC) (pr : Probability M x b ν)
    (h : Generic (randomOrder laws pr) G) (mf : M.Map f M.omega b) (inc : Inc M f)
    (join : UnionSeq M f a) : a ∈ G ↔ ∃ n, M.mem n M.omega ∧ M.app f n ∈ G := by
  have ma := pr.1.2.2.2 f a mf join
  constructor
  · intro ha
    obtain ⟨d,hd⟩ := downward_code laws mf
    obtain ⟨p,hp,yes|no⟩ := h.ground d
    · obtain ⟨_,n,hn,sub⟩ := (hd _).mp yes
      exact ⟨n,hn,lift_event laws pr h hp (mf.2 _ hn).1 (agrees_sub laws pr sub)⟩
    have pv : Positive M b ν p := h.valid _ hp
    obtain ⟨u,hu⟩ := intersection laws p a
    have vu : Positive M b ν u :=
      h.valid _ ((filter_cap laws pr h pv.1 ma hu).mpr ⟨hp,ha⟩)
    obtain ⟨g,mg,cg⟩ := restricted_sequence laws pr.1 pv.1 mf
    have zeros (n) (hn : M.mem n M.omega) : M.app ν (M.app g n) = M.empty := by
      by_contra pos
      have m := (mg.2 _ hn).1
      apply no (M.app g n)
      · exact ⟨⟨m,pos⟩,pv,agrees_sub laws pr (fun z hz => ((cg n hn z).mp hz).1)⟩
      · exact (hd _).mpr ⟨m,n,hn,fun z hz => ((cg n hn z).mp hz).2⟩
    have ig : Inc M g := by
      intro n hn z hz
      have w := (cg n hn z).mp hz
      exact (cg _ (laws.infinity.1.2 n hn) z).mpr ⟨w.1,inc _ hn _ w.2⟩
    have ug : UnionSeq M g u := by
      intro z
      rw [hu,join]
      constructor
      · rintro ⟨m,n,hn,v⟩
        exact ⟨n,hn,(cg n hn _).mpr ⟨m,v⟩⟩
      · rintro ⟨n,hn,w⟩
        have v := (cg _ hn _).mp w
        exact ⟨v.1,n,hn,v.2⟩
    exfalso
    apply vu.2
    apply laws.ext
    intro v
    rw [pr.2.2.2.2.2.2 g u mg ig ug]
    constructor
    · rintro ⟨n,hn,m⟩
      exact zeros _ hn ▸ m
    · intro m
      exact (laws.empty_spec _ m).elim
  · rintro ⟨n,hn,hg⟩
    exact lift_event laws pr h hg ma (agrees_sub laws pr
      (fun z hz => (join z).mpr ⟨n,hn,hz⟩))

#print axioms filter_limit
end IU11121.Forcing
