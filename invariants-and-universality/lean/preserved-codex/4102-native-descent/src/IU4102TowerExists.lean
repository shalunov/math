import IU4102TowerStep
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem projectPast {F f b i P P' : V} {k : Field} (g : past F i f)
    (p : Projection f i P k) (p' : Projection F b P' k) (s : sub i b)
    {j x : V} (ji : j ∈ i) : val P j x ↔ val P' j x := by
  constructor
  · intro h
    obtain ⟨_,z,C,E,Q,zj,r,e⟩ := (p.2 j x).mp h
    exact (p'.2 j x).mpr ⟨s j ji,z,C,E,Q,((valPast g).mp zj).2,r,e⟩
  · intro h
    obtain ⟨_,z,C,E,Q,zj,r,e⟩ := (p'.2 j x).mp h
    exact (p.2 j x).mpr ⟨ji,z,C,E,Q,(valPast g).mpr ⟨ji,zj⟩,r,e⟩

theorem rowReplace {C D i : V} (e : ∀ v, val C i v ↔ val D i v) (x : V) :
    row C i x ↔ row D i x :=
  ⟨fun ⟨v,h,k⟩ => ⟨v,(e v).mp h,k⟩,fun ⟨v,h,k⟩ => ⟨v,(e v).mpr h,k⟩⟩

theorem relReplace {E G i : V} (e : ∀ v, val E i v ↔ val G i v) (x y : V) :
    rel E i x y ↔ rel G i x y :=
  ⟨fun ⟨v,h,k⟩ => ⟨v,(e v).mp h,k⟩,fun ⟨v,h,k⟩ => ⟨v,(e v).mpr h,k⟩⟩

theorem codePastIff {w a L C D i x : V} (l : ladder w a L)
    (e : ∀ j, j ∈ i → ∀ y, row C j y ↔ row D j y) :
    code w L C i x ↔ code w L D i x := by
  have step (j : V) (sj : succ j i) :
      graph x (el w) (row C j) ↔ graph x (el w) (row D j) := by
    have eq : row C j = row D j := funext fun y => propext (e j ((sj j).mpr (.inr rfl)) y)
    rw [eq]
  constructor
  · rintro (h|⟨j,sj,g⟩|⟨h,g,k⟩)
    · exact .inl h
    · exact .inr (.inl ⟨j,sj,(step j sj).mp g⟩)
    · exact .inr (.inr ⟨h,g,fun n j y nj xy =>
        (e j (ladderRankBelow l nj) y).mp (k n j y nj xy)⟩)
  · rintro (h|⟨j,sj,g⟩|⟨h,g,k⟩)
    · exact .inl h
    · exact .inr (.inl ⟨j,sj,(step j sj).mpr g⟩)
    · exact .inr (.inr ⟨h,g,fun n j y nj xy =>
        (e j (ladderRankBelow l nj) y).mpr (k n j y nj xy)⟩)

theorem samePastIff {w a L E F i x y : V} (l : ladder w a L)
    (e : ∀ j, j ∈ i → ∀ r s, rel E j r s ↔ rel F j r s) :
    same L E i x y ↔ same L F i x y := by
  have h (j r s : V) (ji : j ∈ i) : hit E j r s ↔ hit F j r s := by
    constructor
    · intro m k p kp
      obtain ⟨n,q,nq,pq⟩ := m k p kp
      exact ⟨n,q,nq,(e j ji p q).mp pq⟩
    · intro m k p kp
      obtain ⟨n,q,nq,pq⟩ := m k p kp
      exact ⟨n,q,nq,(e j ji p q).mpr pq⟩
  constructor
  · rintro (z|⟨j,s,k,t⟩|⟨l',k⟩)
    · exact .inl z
    · have ji := (s j).mpr (.inr rfl)
      exact .inr (.inl ⟨j,s,(h j x y ji).mp k,(h j y x ji).mp t⟩)
    · exact .inr (.inr ⟨l',fun k' j u v a' x' y' =>
        (e j (ladderRankBelow l a') u v).mp (k k' j u v a' x' y')⟩)
  · rintro (z|⟨j,s,k,t⟩|⟨l',k⟩)
    · exact .inl z
    · have ji := (s j).mpr (.inr rfl)
      exact .inr (.inl ⟨j,s,(h j x y ji).mpr k,(h j y x ji).mpr t⟩)
    · exact .inr (.inr ⟨l',fun k' j u v a' x' y' =>
        (e j (ladderRankBelow l a') u v).mpr (k k' j u v a' x' y')⟩)

theorem recordedRow {C i c : V} {A : V → Prop} (f : fam C A) (ic : val C i c) (x : V) :
    row C i x ↔ x ∈ c :=
  ⟨fun ⟨_r,h,k⟩ => (unique f h ic) ▸ k,fun h => ⟨c,ic,h⟩⟩

theorem recordedRel {C i c : V} {A : V → Prop} (f : fam C A) (ic : val C i c) (x y : V) :
    rel C i x y ↔ val c x y :=
  ⟨fun ⟨_r,h,k⟩ => (unique f h ic) ▸ k,fun h => ⟨c,ic,h⟩⟩

/-- Build the actual original IU4102 tower, not an allocated abstract
family. Its C, E and Q are internal Replacement graphs indexed by all
i ≤ a; the literal code and same equations hold at every rank. -/
theorem towerExists (H : ZF V) {w a L : V} (hw : omega w) (ha : ord a)
    (lad : ladder w a L) : ∃ C E Q, tower w a L C E Q := by
  obtain ⟨b,hb⟩ := adjunction H a a
  have ob := succOrd ha hb
  obtain ⟨F,hF⟩ := internalFunctionalRecursion (p := towerProgram)
    (s := push w fun _ => L) H ob (towerRecTotal H hw lad) b (.inr rfl)
  have hs : StageHistory F b := towerHistory hF
  obtain ⟨C,pC⟩ := projectionExists H hs .codes
  obtain ⟨E,pE⟩ := projectionExists H hs .relation
  obtain ⟨Q,pQ⟩ := projectionExists H hs .quotient
  have dom : el b = fun i => le i a := funext fun i => propext (hb i)
  refine ⟨C,E,Q,dom ▸ pC.1,dom ▸ pE.1,dom ▸ pQ.1,?_⟩
  intro i ia
  have ib := (hb i).mpr ia
  obtain ⟨x,ix⟩ := total hF.1 ib
  obtain ⟨r,rF,t⟩ := hF.2 i x ib ix
  obtain ⟨C',E',c,e,q,c',e',cc,ee,qq,rx⟩ :=
    (towerProgramRead (push w fun _ => L) i r x).mp t
  have vc : val C i c := (pC.2 i c).mpr ⟨ib,x,c,e,q,ix,rx,rfl⟩
  have ve : val E i e := (pE.2 i e).mpr ⟨ib,x,c,e,q,ix,rx,rfl⟩
  have vq : val Q i q := (pQ.2 i q).mpr ⟨ib,x,c,e,q,ix,rx,rfl⟩
  have ec (j : V) (ji : j ∈ i) (y : V) : row C' j y ↔ row C j y :=
    rowReplace (fun u => projectPast rF c' pC (ob.1 i ib) ji) y
  have er (j : V) (ji : j ∈ i) (y z : V) : rel E' j y z ↔ rel E j y z :=
    relReplace (fun u => projectPast rF e' pE (ob.1 i ib) ji) y z
  refine ⟨?_,?_,?_⟩
  · intro x'
    exact (recordedRow pC.1 vc x').trans ((cc x').trans (codePastIff lad ec))
  · intro p
    refine (recordedRow pE.1 ve p).trans ((ee p).trans ⟨?_,?_⟩)
    · rintro ⟨u,v,uc,vc',uv,s⟩
      exact ⟨u,v,(recordedRow pC.1 vc u).mpr uc,(recordedRow pC.1 vc v).mpr vc',uv,
        (samePastIff lad er).mp s⟩
    · rintro ⟨u,v,uc,vc',uv,s⟩
      exact ⟨u,v,(recordedRow pC.1 vc u).mp uc,(recordedRow pC.1 vc v).mp vc',uv,
        (samePastIff lad er).mpr s⟩
  · intro A
    refine (recordedRow pQ.1 vq A).trans ((qq A).trans ⟨?_,?_⟩)
    · rintro (h|⟨pos,y,yc,cy⟩)
      · exact .inl h
      · exact .inr ⟨pos,y,(recordedRow pC.1 vc y).mpr yc,fun z =>
          (cy z).trans (and_congr (recordedRow pC.1 vc z).symm (recordedRel pE.1 ve y z).symm)⟩
    · rintro (h|⟨pos,y,yc,cy⟩)
      · exact .inl h
      · exact .inr ⟨pos,y,(recordedRow pC.1 vc y).mp yc,fun z =>
          (cy z).trans (and_congr (recordedRow pC.1 vc z) (recordedRel pE.1 ve y z))⟩

end IU4102.Native
