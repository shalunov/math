import IU13BCandidateValue

namespace IU13B.ModelBT.Wadge.Projective.Candidate
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
variable {M : ZFCModel.{0}} {D E F G H I J R S T U A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1500000

theorem table (l : Founded M R) :
    ∃ T f, (∀ x, M.mem x T ↔ ∃ i, M.mem i M.omega ∧ Val M M.omega R i x) ∧
      M.Rel M.omega T f (Val M M.omega R) ∧
      ∀ i x, M.atPair f i x ↔ M.mem i M.omega ∧ Val M M.omega R i x := by
  let env := push M.omega (M.env R)
  obtain ⟨D,d⟩ := M.cut M.omega env
    (fun s => ∃ x, Val M (s 1) (s 2) (s 0) x) (by apply ZFCModel.D.some; apply dVal)
  change ∀ i, M.mem i D ↔ M.mem i M.omega ∧ ∃ x, Val M M.omega R i x at d
  obtain ⟨φ,w⟩ := dVal M 2 3 1 0
  have eq (i x) : φ.holds M.mem (push x (push i env)) ↔ Val M M.omega R i x := w _
  obtain ⟨T,t⟩ := M.laws.replacement φ env D (fun i hi => by
    obtain ⟨a,x,hx⟩ := (d _).mp hi
    exact ⟨x,(eq _ _).mpr hx,fun _ h => unique l a ((eq _ _).mp h) hx⟩)
  have ran (x) : M.mem x T ↔ ∃ i, M.mem i M.omega ∧ Val M M.omega R i x := by
    refine (t _).trans (exists_congr fun i => ?_)
    rw [eq,d]
    exact ⟨fun u => ⟨u.1.1,u.2⟩,fun u => ⟨⟨u.1,x,u.2⟩,u.2⟩⟩
  obtain ⟨f,r⟩ := M.relate M.omega T env (fun s => Val M (s 2) (s 3) (s 0) (s 1))
    (by apply dVal)
  change M.Rel M.omega T f (Val M M.omega R) at r
  refine ⟨T,f,ran,r,fun i x => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨j,y,hj,hy,e⟩ := r.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    exact ⟨hj,(r.2 _ _ hj hy).mp h⟩
  rintro ⟨hi,v⟩
  exact (r.2 _ _ hi ((ran _).mpr ⟨i,hi,v⟩)).mpr v

theorem extend (c : Cert M M.omega R f) (d : Step M M.omega R f i x) :
    Val M M.omega R i x := by
  let g := M.adjoin f (M.ordered i x)
  have old {j y} (h : M.atPair f j y) : M.atPair g j y := (M.adjoin_iff _ _ _).mpr (.inl h)
  refine ⟨g,?_,(M.adjoin_iff _ _ _).mpr (.inr rfl)⟩
  intro j y hj h
  have s : Step M M.omega R f j y := by
    rcases (M.adjoin_iff _ _ _).mp h with e|e
    · exact c _ _ hj e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    exact d
  constructor
  · intro k hk t
    obtain ⟨z,a,b⟩ := s.1 _ hk t
    exact ⟨z,old a,b⟩
  intro z m
  obtain ⟨k,hk,t,v⟩ := s.2 _ m
  exact ⟨k,hk,t,old v⟩

theorem total (l : Founded M R) (hi : M.mem i M.omega) : ∃ x, Val M M.omega R i x := by
  obtain ⟨T,f,ran,_,tab⟩ := table l
  obtain ⟨B,b⟩ := M.cut M.omega (M.env f)
    (fun s => ¬∃ x, M.atPair (s 1) (s 0) x) (by int16410)
  change ∀ j, M.mem j B ↔ M.mem j M.omega ∧ ¬∃ x, M.atPair f j x at b
  apply Classical.byContradiction
  intro bad
  obtain ⟨j,hj,t⟩ := l B (fun _ u => ((b _).mp u).1)
    ⟨i,(b _).mpr ⟨hi,fun ⟨x,h⟩ => bad ⟨x,((tab _ _).mp h).2⟩⟩⟩
  obtain ⟨jω,no⟩ := (b _).mp hj
  obtain ⟨x,hx⟩ := M.cut T (push M.omega (push R (push j (M.env f))))
    (fun s => ∃ k, M.mem k (s 1) ∧ M.atPair (s 2) k (s 3) ∧ M.atPair (s 4) k (s 0))
    (by int16410)
  change ∀ y, M.mem y x ↔ M.mem y T ∧ ∃ k, M.mem k M.omega ∧ M.atPair R k j ∧ M.atPair f k y at hx
  apply no
  refine ⟨x,(tab _ _).mpr ⟨jω,extend (f := f) ?_ ?_⟩⟩
  · intro k y hk h
    obtain ⟨a,c⟩ := (((tab _ _).mp h).2).children hk
    constructor
    · intro n hn u
      obtain ⟨z,v,m⟩ := a n hn u
      exact ⟨z,(tab _ _).mpr ⟨hn,v⟩,m⟩
    intro z m
    obtain ⟨n,hn,u,v⟩ := c z m
    exact ⟨n,hn,u,(tab _ _).mpr ⟨hn,v⟩⟩
  refine ⟨?_,fun _ u => ((hx _).mp u).2⟩
  intro k hk e
  have found : ∃ y, M.atPair f k y :=
    Classical.byContradiction fun n => t k ((b _).mpr ⟨hk,n⟩) e
  obtain ⟨y,u⟩ := found
  exact ⟨y,u,(hx _).mpr ⟨(ran _).mpr ⟨k,(tab _ _).mp u⟩,k,hk,e,u⟩⟩

end IU13B.ModelBT.Wadge.Projective.Candidate
