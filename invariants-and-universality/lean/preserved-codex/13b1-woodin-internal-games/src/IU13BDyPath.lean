import IU13BDyMid

/-! Internal bisection histories carry the index and both exact endpoints. -/
namespace IU13B.ModelBT.Line.Dyad
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU13B.ModelBT.Line.Intervals IU13B.ModelBT.Wadge
universe u
variable {M : ZFCModel.{u}} {L : Line M} {a b c d p q x y i j k F J R u v I t r T B D f g : M.obj}

def Center (M : ZFCModel.{u}) (F a b c : M.obj) :=
  ∃ w, w = M.ordered a b ∧ M.atPair F w c

def Walk (M : ZFCModel.{u}) (o e J z one F x u : M.obj) :=
  M.Map u o J ∧ PairAt M u e z one ∧ ∀ i a b, PairAt M u i a b →
    ∃ c j, Center M F a b c ∧ j = M.succ i ∧
      ((M.mem i x ∧ PairAt M u j c b) ∨ (¬M.mem i x ∧ PairAt M u j a c))

theorem dWalk (M : ZFCModel.{u}) (o e J z one F x u : Nat) :
    M.D (fun t => Walk M (t o) (t e) (t J) (t z) (t one) (t F) (t x) (t u)) := by
  unfold Walk Center
  repeat first | apply D.graph | apply def_pairAt | apply D.succEq | apply D.atPair |
    apply D.orderedEq | apply D.atom | apply D.both | apply D.either | apply D.neg |
    apply D.every | apply D.some | apply D.imp

structure Setup (L : Line M) (J F : M.obj) : Prop where
  valid : L.Valid
  tab : Table L F
  dom : M.Product M.omega L.order J

abbrev Path (L : Line M) (J F x u : M.obj) := Walk M M.omega M.empty J L.z L.o F x u

theorem unique (w : Path L J F x u) (a' : PairAt M u i a b) (b' : PairAt M u i c d) :
    a = c ∧ b = d := by
  obtain ⟨z,m,r'⟩ := a'
  obtain ⟨y,n,s⟩ := b'
  obtain rfl := (map_at w.1 m).symm.trans (map_at w.1 n)
  exact (rows_unique r' s).2

theorem info (s : Setup L J F) (w : Path L J F x u) (h : PairAt M u i a b) :
    M.mem i M.omega ∧ L.lt a b := by
  obtain ⟨z,m,_,rfl,rfl⟩ := h
  obtain ⟨_,_,_,l,e⟩ := (s.dom _).mp (pair_domain w.1 m).2
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  exact ⟨(pair_domain w.1 m).1,l⟩

theorem step (s : Setup L J F) (w : Path L J F x u) (h : PairAt M u i a b) :
    ∃ c, Mid L a b c ∧ Center M F a b c ∧
      ((M.mem i x ∧ PairAt M u (M.succ i) c b) ∨
       (¬ M.mem i x ∧ PairAt M u (M.succ i) a c)) := by
  obtain ⟨c,_,⟨_,rfl,m⟩,rfl,t'⟩ := w.2.2 i a b h
  exact ⟨c,s.tab.2 _ _ _ (info s w h).2 m,⟨_,rfl,m⟩,t'⟩

theorem exists_row (w : Path L J F x u) :
    ∀ i, M.mem i M.omega → ∃ a b, PairAt M u i a b := by
  refine M.induct (M.env u) (fun t => ∃ a b, PairAt M (t 1) (t 0) a b)
    (by apply D.some; apply D.some; apply def_pairAt) ⟨_,_,w.2.1⟩ ?_
  rintro i _ ⟨a,b,h⟩
  obtain ⟨c,_,_,rfl,⟨_,p⟩|⟨_,p⟩⟩ := w.2.2 i a b h
  · exact ⟨_,_,p⟩
  · exact ⟨_,_,p⟩

def Move (M : ZFCModel.{u}) (F R z y : M.obj) :=
  ∃ i a b c j, Row M z i a b ∧ Center M F a b c ∧ j = M.succ i ∧
    ((M.atPair R i c ∧ Row M y j c b) ∨ (¬ M.atPair R i c ∧ Row M y j a c))

theorem auto (s : Setup L J F) (R : M.obj) :
    ∃ u, M.Map u M.omega J ∧ PairAt M u M.empty L.z L.o ∧
      ∀ i a b, PairAt M u i a b → ∃ c, Center M F a b c ∧
        ((M.atPair R i c ∧ PairAt M u (M.succ i) c b) ∨
          (¬ M.atPair R i c ∧ PairAt M u (M.succ i) a c)) := by
  obtain ⟨G,h⟩ := M.relate J J (push F (M.env R))
    (fun t => Move M (t 2) (t 3) (t 0) (t 1)) (by
      unfold Move Center
      repeat first | apply def_row | apply D.succEq | apply D.atPair | apply D.orderedEq |
        apply D.both | apply D.either | apply D.neg | apply D.some)
  change M.Rel J J G (Move M F R) at h
  have mk (i a b) (m : M.mem i M.omega) (k : L.lt a b) :
      M.mem (M.ordered i (M.ordered a b)) J := (s.dom _).mpr ⟨_,_,m,k,rfl⟩
  obtain ⟨g,hg,d'⟩ := select h fun z hz => by
    obtain ⟨i,p,hi,hp,rfl⟩ := (s.dom _).mp hz
    obtain ⟨P,e,_,_,k⟩ := s.valid.tables
    obtain ⟨a,b,_,_,rfl⟩ := (e _).mp (k _ hp)
    have at' := (s.tab.1.2 _ hp).2
    have m := s.tab.2 a b _ hp at'
    have t' := M.laws.infinity.1.2 _ hi
    by_cases b' : M.atPair R i (M.app F (M.ordered a b))
    · exact ⟨_,mk _ _ _ t' m.2.1,_,_,_,_,_,⟨_,rfl,rfl⟩,⟨_,rfl,at'⟩,rfl,
        .inl ⟨b',_,rfl,rfl⟩⟩
    · exact ⟨_,mk _ _ _ t' m.1,_,_,_,_,_,⟨_,rfl,rfl⟩,⟨_,rfl,at'⟩,rfl,
        .inr ⟨b',_,rfl,rfl⟩⟩
  obtain ⟨u,m,k⟩ := M.iterate hg (mk _ _ _ M.laws.infinity.1.1 s.valid.pos)
  refine ⟨u,m,⟨_,k.1,_,rfl,rfl⟩,?_⟩
  rintro i a b ⟨z,edge,y⟩
  obtain ⟨_,_,_,c,_,row,mid,rfl,d⟩ := d' z (pair_domain m edge).2
  obtain ⟨rfl,rfl,rfl⟩ := rows_unique row y
  have t' := k.2 _ _ _ _ edge (hg.2 _ (pair_domain m edge).2).2 rfl
  refine ⟨c,mid,?_⟩
  rcases d with ⟨o,w⟩|⟨o,w⟩
  · exact .inl ⟨o,_,t',w⟩
  · exact .inr ⟨o,_,t',w⟩

end IU13B.ModelBT.Line.Dyad
