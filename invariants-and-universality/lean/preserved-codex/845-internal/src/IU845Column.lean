import IU845Null
namespace IU845
universe u
variable {M : Type u} [L.Structure M] {w C coin z o Y q A B v r t n N : M}

theorem Cylinder.borel (h : Cylinder C n r A) (nw : n ∈ₘ w) (rc : r ∈ₘ C) :
    Borel w C A :=
  ⟨fun x hx => ((h x).mp hx).1,fun _ _ e => e n r A nw rc h⟩

theorem Scope.zeroTape (s : Scope w C coin z o Y q) : z ∈ₘ C :=
  (s.2.2.1 z).mpr (fun i h => (s.2.2.2.1 i h).elim)

theorem singletonZero (Z : ZF M) (s : Scope w C coin z o Y q) :
    ∃ T, Borel w C T ∧ ∀ t, t ∈ₘ T ↔ t = z := by
  let P (i x : M) := x ∈ₘ C ∧ MatchBits i z x
  have dp : D (fun v : Fin 2 → M => P (v 0) (v 1)) := by
    unfold P MatchBits
    by_formula
  have ep : ∀ i, i ∈ₘ w → ∃ A, Borel w C A ∧ ∀ t, t ∈ₘ A ↔ P i t := by
    intro i iw
    obtain ⟨B,h⟩ := Z.cylinder C i z
    exact ⟨B,h.borel iw s.zeroTape,h⟩
  obtain ⟨T,b,e⟩ := Z.borelAll s.1 C P dp ep
  refine ⟨T,b,?_⟩
  intro t
  rw [e t]
  constructor
  · rintro ⟨tc,h⟩
    apply Z.emptyEq _ s.2.2.2.1
    intro i it
    obtain ⟨j,ij,jw⟩ := s.1.1.2 i ((s.2.2.1 t).mp tc i it)
    exact s.2.2.2.1 i (((h j jw).2 i ((ij i).mpr (.inr rfl))).mpr it)
  · rintro rfl
    exact ⟨s.zeroTape,fun _ _ => ⟨s.zeroTape,fun _ _ => Iff.rfl⟩⟩

/-- Punctured zero cylinders decrease to the empty set. Each contains
an entire cylinder one level longer, with the prescribed fair weight. -/
theorem smallCylinder (Z : ZF M) (s : Scope w C coin z o Y q)
    (p : M) (hp : Frac w p) (pos : ∃ i j, OP i j p ∧ ¬ EmptySet i) :
    ∃ n, n ∈ₘ w ∧ n ≠ z ∧ ∀ r B b, r ∈ₘ C → Cylinder C n r B →
      At coin B b → ¬ p ∈ₘ b := by
  have law := s.2.2.2.2.2.1.1.1
  obtain ⟨T,tb,t⟩ := singletonZero Z s
  let P (i x : M) := (x ∈ₘ C ∧ MatchBits i z x) ∧ ¬ x ∈ₘ T
  have d : D (fun v : Fin 2 → M => P (v 0) (v 1)) := by
    unfold P MatchBits
    by_formula
  have ex : ∀ i, i ∈ₘ w → ∃ A, Borel w C A ∧ ∀ x, x ∈ₘ A ↔ P i x := by
    intro i iw
    obtain ⟨B,h⟩ := Z.cylinder C i z
    obtain ⟨D,diff⟩ := Z.hasDiff B T
    exact ⟨D,Borel.diff s.1 (h.borel iw s.zeroTape) tb Z diff,
      fun x => (diff x).trans (and_congr_left' (h x))⟩
  obtain ⟨f,g,e⟩ := Z.setSequence w P (Borel w C) d ex
  have dec : Decreasing f := by
    intro i j B D ij ib jd x xd
    obtain ⟨⟨xc,h⟩,nt⟩ := (e j D jd x).mp xd
    exact (e i B ib x).mpr ⟨⟨xc,fun k ki =>
      h k (Z.natTrans s.1 j (g.pair jd).1 i ij k ki)⟩,nt⟩
  have van : Vanishes f := by
    intro x
    by_contra bad
    have all (i : M) (iw : i ∈ₘ w) : P i x := by
      obtain ⟨D,id'⟩ := g.get iw
      exact (e i D id' x).mp (Classical.byContradiction fun n => bad ⟨i,D,id',n⟩)
    obtain ⟨l,_,lw⟩ := s.1.1.1
    obtain ⟨⟨xc,_⟩,nt⟩ := all l lw
    apply nt
    apply (t x).mpr
    apply Z.emptyEq _ s.2.2.2.1
    intro i ix
    obtain ⟨j,ij,jw⟩ := s.1.1.2 i ((s.2.2.1 x).mp xc i ix)
    exact s.2.2.2.1 i (((all j jw).1.2 i ((ij i).mpr (.inr rfl))).mpr ix)
  obtain ⟨i,D,v,id',dv,nv⟩ := law.2.2.2 f g dec van p hp pos
  have iw := (g.pair id').1
  obtain ⟨n,h,nw⟩ := s.1.1.2 i iw
  have hi := (h i).mpr (.inr rfl)
  obtain ⟨r,hr⟩ := Z.pair i i
  have rc := (s.2.2.1 r).mpr fun l lr => (((hr l).mp lr).elim id id).symm ▸ iw
  obtain ⟨B,cy⟩ := Z.cylinder C n r
  have bd : Sub B D := by
    intro x xb
    obtain ⟨xc,m⟩ := (cy x).mp xb
    apply (e i D id' x).mpr
    refine ⟨⟨xc,?_⟩,?_⟩
    · intro j ji
      refine iff_of_false (s.2.2.2.1 j) ?_
      intro jx
      have eq := ((hr j).mp ((m j ((h j).mpr (.inl ji))).mpr jx)).elim id id
      subst j
      exact Z.noCycle ji ji
    · intro xt
      exact s.2.2.2.1 i ((t x).mp xt ▸ (m i hi).mp ((hr i).mpr (.inl rfl)))
  obtain ⟨_,_,_,_,b,_,_,_,_,_,_,fair⟩ := s.2.2.2.2.2.1.2 n nw
  have sub := law.mono Z s.1 (fair r B rc cy) dv bd
  refine ⟨n,nw,fun eq => s.2.2.2.1 i (eq ▸ hi),?_⟩
  intro a X u' ac cx xu pu
  exact nv (sub p (law.1.uniq xu (fair a X ac cx) ▸ pu))

theorem testColumn (Z : ZF M) (s : Scope w C coin z o Y q)
    (test : Test w C coin z N) (tc : t ∈ₘ C) :
    ∃ A, At coin A z ∧ ∀ x, x ∈ₘ A ↔ x ∈ₘ C ∧ At N x t := by
  obtain ⟨_,f,g,level,sect⟩ := test
  have law := s.2.2.2.2.2.1.1.1
  let P (i x : M) := x ∈ₘ C ∧ ∀ H, At f i H → At H x t
  have d : D (fun v : Fin 2 → M => P (v 0) (v 1)) := by
    unfold P
    by_formula
  have ex : ∀ i, i ∈ₘ w → ∃ A, Borel w C A ∧ ∀ x, x ∈ₘ A ↔ P i x := by
    intro i iw
    by_cases iz : i = z
    · exact ⟨C,borelBase w C,fun _ =>
        ⟨fun xc => ⟨xc,fun _ h => ((g.pair h).1.2 iz).elim⟩,And.left⟩⟩
    obtain ⟨H,ih⟩ := g.get ⟨iw,iz⟩
    obtain ⟨A,v,_,_,_,ha,av,_⟩ := (level i H ih).2 t tc
    refine ⟨A,(law.1.pair av).1,?_⟩
    intro x
    rw [ha x]
    exact and_congr_right fun _ => ⟨fun e _ h => g.uniq ih h ▸ e,fun e => e H ih⟩
  obtain ⟨A,ba,ha⟩ := Z.borelAll s.1 C P d ex
  obtain ⟨v,av⟩ := law.1.get ba
  have eq (x : M) : x ∈ₘ A ↔ x ∈ₘ C ∧ At N x t := by
    rw [ha x]
    refine and_congr_right fun xc => ?_
    rw [sect x t xc tc]
    exact ⟨fun h i H ih => (h i (g.pair ih).1.1).2 H ih,
      fun h i _ => ⟨xc,h i⟩⟩
  refine ⟨A,zero_of_small s Z av ?_,eq⟩
  intro p hp pos pv
  obtain ⟨i,iw,iz,bound⟩ := smallCylinder Z s p hp pos
  obtain ⟨H,ih⟩ := g.get ⟨iw,iz⟩
  obtain ⟨S,u',r,B,b,hs,su,rc,cy,bb,le⟩ := (level i H ih).2 t tc
  have sub : Sub A S := fun x xa => (hs x).mpr ⟨((ha x).mp xa).1,
    (((ha x).mp xa).2 i iw).2 H ih⟩
  exact bound r B b rc cy bb (le p (law.mono Z s.1 av su sub p pv))
end IU845
