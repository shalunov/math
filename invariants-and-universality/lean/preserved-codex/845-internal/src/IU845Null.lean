import IU845Borel
namespace IU845
universe u
variable {M : Type u} [L.Structure M] {w C coin z o Y q A B v : M}

theorem remove_null (Z : ZF M) (s : Scope w C coin z o Y q)
    (a : At coin A v) (b : At coin B z) :
    ∃ T, At coin T v ∧ Diff A B T := by
  have law := s.2.2.2.2.2.1.1.1
  obtain ⟨T,t⟩ := Z.hasDiff A B
  have tb := Borel.diff s.1 (law.1.pair a).1 (law.1.pair b).1 Z t
  obtain ⟨D,d⟩ := Z.hasDiff A T
  obtain ⟨u',tu⟩ := law.1.get tb
  obtain ⟨c,dc⟩ := law.1.get (Borel.diff s.1 (law.1.pair a).1 tb Z d)
  have db : Sub D B := by
    intro i id'
    obtain ⟨ia,nt⟩ := (d i).mp id'
    exact Classical.byContradiction fun n => nt ((t i).mpr ⟨ia,n⟩)
  have dz := null_sub_borel Z s.1 s.2.2.2.1 law dc b db
  have dis : Disjoint T D := fun i it id' => ((d i).mp id').2 it
  have uni : Union T D A := by
    intro i
    rw [d i]
    exact ⟨fun ia => (Classical.em (i ∈ₘ T)).imp_right fun n => ⟨ia,n⟩,
      fun e => e.elim (fun it => ((t i).mp it).1) And.left⟩
  have eq : u' = v := by
    rcases law.2.2.1 T D A u' c v dis uni tu dc a with ⟨e,cv⟩|⟨_,e⟩|⟨_,nc,_⟩
    · exact (Z.emptyEq e s.2.2.2.1).trans (dz.symm.trans cv)
    · exact e
    · exact (nc (dz.symm ▸ s.2.2.2.1)).elim
  exact ⟨T,eq ▸ tu,t⟩

theorem null_union_pair (Z : ZF M) (s : Scope w C coin z o Y q)
    (a : At coin A z) (b : At coin B z) : ∃ T, At coin T z ∧ Union A B T := by
  have law := s.2.2.2.2.2.1.1.1
  have ba := (law.1.pair a).1
  have bb := (law.1.pair b).1
  obtain ⟨T,t⟩ := Z.hasUnion A B
  obtain ⟨X,x⟩ := Z.hasDiff C A
  obtain ⟨D,d⟩ := Z.hasDiff X B
  have db := Borel.diff s.1 (Borel.diff s.1 (borelBase w C) ba Z x) bb Z d
  have ct : Diff C D T := by
    intro r
    rw [t r,d r,x r]
    constructor
    · intro e
      exact ⟨e.elim (ba.1 r) (bb.1 r),fun h => e.elim h.1.2 h.2⟩
    · exact fun e => or_iff_not_imp_left.mpr fun na =>
        Classical.byContradiction fun nb => e.2 ⟨⟨e.1,na⟩,nb⟩
  obtain ⟨v,tv⟩ := law.1.get (Borel.diff s.1 (borelBase w C) db Z ct)
  obtain ⟨R,rv,hr⟩ := remove_null Z s tv a
  have rb : Sub R B := fun r rr =>
    ((t r).mp ((hr r).mp rr).1).resolve_left ((hr r).mp rr).2
  exact ⟨T,null_sub_borel Z s.1 s.2.2.2.1 law rv b rb ▸ tv,t⟩

set_option maxHeartbeats 750000 in
theorem null_union (Z : ZF M) (s : Scope w C coin z o Y q) (P : M → M → Prop)
    (dp : D (fun v : Fin 2 → M => P (v 0) (v 1)))
    (ex : ∀ i, i ∈ₘ w → ∃ A, At coin A z ∧ ∀ t, t ∈ₘ A ↔ P i t) :
    ∃ B, At coin B z ∧ ∀ t, t ∈ₘ B ↔ ∃ i, i ∈ₘ w ∧ P i t := by
  have law := s.2.2.2.2.2.1.1.1
  obtain ⟨f,hf,ef⟩ := Z.setSequence w P (fun A => At coin A z) dp ex
  obtain ⟨A,ba,ha⟩ := Z.borelSome w C P dp (by
    intro i iw
    obtain ⟨B,b,h⟩ := ex i iw
    exact ⟨B,(law.1.pair b).1,h⟩)
  obtain ⟨v,av⟩ := law.1.get ba
  let R (i t : M) := t ∈ₘ A ∧ ∀ j B, j ∈ₘ i → At f j B → ¬ t ∈ₘ B
  have dr : D (fun u : Fin 2 → M => R (u 0) (u 1)) := by
    unfold R
    by_formula
  have rem : ∀ i, i ∈ₘ w → ∃ T, At coin T v ∧ ∀ t, t ∈ₘ T ↔ R i t := by
    apply Z.omegaInd s.1 (fun i => ∃ T, At coin T v ∧ ∀ t, t ∈ₘ T ↔ R i t)
    · unfold R
      by_formula
    · exact fun n en => ⟨A,av,fun t =>
        ⟨fun h => ⟨h,fun j _ ji => (en j ji).elim⟩,And.left⟩⟩
    · rintro i iw ⟨T,tv,e⟩ j ij
      obtain ⟨B,ib⟩ := hf.get iw
      obtain ⟨K,kv,diff⟩ := remove_null Z s tv (hf.pair ib).2
      refine ⟨K,kv,?_⟩
      intro t
      rw [diff t,e t]
      constructor
      · rintro ⟨⟨ta,h⟩,nb⟩
        refine ⟨ta,?_⟩
        intro l D lj ld td
        rcases (ij l).mp lj with li|rfl
        · exact h l D li ld td
        · exact nb (hf.uniq ld ib ▸ td)
      · exact fun h => ⟨⟨h.1,fun l D li => h.2 l D ((ij l).mpr (.inl li))⟩,
          h.2 i B ((ij i).mpr (.inr rfl)) ib⟩
  obtain ⟨g,hg,eg⟩ := Z.setSequence w R (fun T => At coin T v) dr rem
  have gb : Graph g (fun i => i ∈ₘ w) (Borel w C) := by
    refine ⟨?_,hg.2⟩
    intro p h
    obtain ⟨i,T,iw,tv,r⟩ := hg.1 p h
    exact ⟨i,T,iw,(law.1.pair tv).1,r⟩
  have down : Decreasing g := by
    intro i j B T ij ib jt t tt
    obtain ⟨ta,h⟩ := (eg j T jt t).mp tt
    exact (eg i B ib t).mpr ⟨ta,fun l D li =>
      h l D (Z.natTrans s.1 j (hg.pair jt).1 i ij l li)⟩
  have van : Vanishes g := by
    intro t
    by_cases ta : t ∈ₘ A
    · obtain ⟨i,iw,p⟩ := (ha t).mp ta
      obtain ⟨B,ib⟩ := hf.get iw
      obtain ⟨j,ij,jw⟩ := s.1.1.2 i iw
      obtain ⟨T,jt⟩ := hg.get jw
      exact ⟨j,T,jt,fun tt => ((eg j T jt t).mp tt).2 i B
        ((ij i).mpr (.inr rfl)) ib ((ef i B ib t).mpr p)⟩
    · obtain ⟨i,_,iw⟩ := s.1.1.1
      obtain ⟨T,it⟩ := hg.get iw
      exact ⟨i,T,it,fun tt => ta ((eg i T it t).mp tt).1⟩
  refine ⟨A,zero_of_small s Z av ?_,ha⟩
  intro p hp pos pv
  obtain ⟨i,T,u',it,tu,nu⟩ := law.2.2.2 g gb down van p hp pos
  exact nu (law.1.uniq (hg.pair it).2 tu ▸ pv)
end IU845
