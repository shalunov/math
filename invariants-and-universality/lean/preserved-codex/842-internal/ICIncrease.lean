import ICCapacity
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A B C X Y L K M R : V}

variable {κ D P T U W : V}
noncomputable section
namespace ZF
variable (h : ZF z w)
include h

theorem fitsZero (fq : fn q (members C) (members Y)) (pk : law z w (allY Y) κ) :
    ∃ m, fits z w C q κ m := by
  obtain ⟨m,lm,p⟩ := h.nullLaw C
  exact ⟨m,(h.allowIff fq pk lm).mpr fun _ _ _ ia => by
    rw [p _ (invSub fq ia)]; exact Mass.nn _⟩

theorem baseSlice (ok : fits z w C q κ L) (lM : law z w (allY C) M) :
    sliceFamily z w C Y q κ L M L := by
  refine ⟨ok,z,z,fun i iz => (h.empty _ iz).elim,fun _ =>
    iff_of_false (h.empty _) (fun ⟨_,_,iz⟩ => h.empty _ iz),(h.sliceIff ok.1 lM ok.1).mpr ?_⟩
  intro b _
  rw [h.meetFull (show sub z b from fun _ e => (h.empty _ e).elim),h.massZero lM,add_zero]

theorem invRemove (fq : fn q (members C) (members Y)) (ib : inverseImage q b B)
    (ia : inverseImage q a A) : inverseImage q (h.remove b a) (h.remove B A) := by
  intro x
  rw [h.remDef,ib,ia]
  constructor
  · rintro ⟨⟨y,xy,yb⟩,no⟩
    exact ⟨y,xy,(h.remDef _ _ _).mpr ⟨yb,fun ya => no ⟨y,xy,ya⟩⟩⟩
  · rintro ⟨y,xy,t⟩
    obtain ⟨yb,ny⟩ := (h.remDef _ _ _).mp t
    exact ⟨⟨y,xy,yb⟩,fun ⟨v,xv,va⟩ => ny (fq.unique xv xy (fq.typed xy).1 ▸ va)⟩

theorem directedSlices (fq : fn q (members C) (members Y)) (pk : law z w (allY Y) κ)
    (ok : fits z w C q κ L) (lM : law z w (allY C) M)
    (sn : sliceFamily z w C Y q κ L M n) (sp : sliceFamily z w C Y q κ L M p) :
    ∃ R, sliceFamily z w C Y q κ L M R ∧ leM n R ∧ leM p R := by
  obtain ⟨on',a,A,ay,ia,as'⟩ := sn
  obtain ⟨op',b,B,by',ib,bs⟩ := sp
  obtain ⟨c,un⟩ := h.union a b
  have cy : sub c Y := fun _ t => ((un _).mp t).elim (ay _) (by' _)
  obtain ⟨D,ic⟩ := h.inverseExists fq c
  obtain ⟨R,lR,cs⟩ := h.sliceExists ok.1 lM (invSub fq ic)
  have less {u t H : V} (lu : law z w (allY C) u) (it : inverseImage q t H)
      (s : sliced z w L M H u) (tc : sub t c) : leM u R := by
    apply (h.massLe lu lR).mpr
    intro x xc
    rw [(h.sliceIff ok.1 lM lu).mp s _ xc,(h.sliceIff ok.1 lM lR).mp cs _ xc]
    apply add_le_add le_rfl
    apply h.massMono lM _ ((h.meetLeft _ _).trans xc)
    intro i t'
    obtain ⟨ix,ih⟩ := (h.meetDef _ _ _).mp t'
    obtain ⟨j,ij,jt⟩ := (it _).mp ih
    exact (h.meetDef _ _ _).mpr ⟨ix,(ic _).mpr ⟨j,ij,tc _ jt⟩⟩
  refine ⟨R,⟨?_,c,D,cy,ic,cs⟩,
    less on'.1 ia as' (fun _ e => (un _).mpr (.inl e)),
    less op'.1 ib bs (fun _ e => (un _).mpr (.inr e))⟩
  apply (h.sliceAllowedIff fq pk ok lM lR cs ic cy).mpr
  intro t T tc it
  have x := (h.sliceAllowedIff fq pk ok lM on'.1 as' ia ay).mp on' _ _
    (h.meetRight t a) (h.invMeet fq it ia)
  have sb : sub (h.remove t a) b := by
    intro i e'
    obtain ⟨v,w'⟩ := (h.remDef _ _ _).mp e'
    exact ((un _).mp (tc _ v)).resolve_left w'
  have y := (h.sliceAllowedIff fq pk ok lM op'.1 bs ib by').mp op' _ _
    sb (h.invRemove fq it ia)
  rw [← h.cutAlong pk (tc.trans cy) a,← h.cutAlong ok.1 (invSub fq it) A,
    ← h.cutAlong lM (invSub fq it) A,add_add_add_comm]
  exact add_le_add x y

theorem increaseExists (fq : fn q (members C) (members Y)) (pk : law z w (allY Y) κ)
    (ok : fits z w C q κ L) (lM : law z w (allY C) M) :
    ∃! R, fits z w C q κ R ∧ increase z w C Y q κ L M R := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨F,pF⟩ := h.namedLaws C
  obtain ⟨B,pB⟩ := h.sep F (sliceFamily z w C Y q κ L M) (by fm)
  have eq (r : V) : e r B ↔ sliceFamily z w C Y q κ L M r :=
    (pB _).trans (and_iff_right_of_imp fun s => (pF _).mpr s.1.1)
  obtain ⟨m,sm,om⟩ := h.supAllowed fq pk (B := B) (fun _ t => ((eq _).mp t).1)
    ⟨L,(eq _).mpr (h.baseSlice ok lM)⟩ (by
      intro a b ab bb
      obtain ⟨r,s,u,v⟩ := h.directedSlices fq pk ok lM ((eq _).mp ab) ((eq _).mp bb)
      exact ⟨r,(eq _).mpr s,u,v⟩)
  refine ⟨m,⟨om,B,eq,sm⟩,?_⟩
  rintro n ⟨_,D,pD,sn⟩
  have db : D = B := h.ext fun r => (pD _).trans (eq _).symm
  subst D
  exact h.lawSupUnique sn sm

theorem increaseGe (inc : increase z w C Y q κ L M R)
    (sn : sliceFamily z w C Y q κ L M n) (ac : sub a C) : mass h n a ≤ mass h R a := by
  obtain ⟨B,eB,sR⟩ := inc
  exact h.leSup sn.1.1 ((eB _).mpr sn) ac _ (sR.2 _ _ (h.atMass sR.1 ac))
end ZF
end
end IU842
