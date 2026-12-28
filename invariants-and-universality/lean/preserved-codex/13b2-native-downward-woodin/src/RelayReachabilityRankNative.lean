import RelayClosedRunNative
set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {P T B J A K F x a : V.obj}

def RankEdge (V : ZFCModel.{0}) (J A F x a y : V.obj) : Prop :=
  V.mem y A ∧ V.atPair J x y ∧ ∃ b, V.atPair F y b ∧ V.mem b a

def ReachRank (V : ZFCModel.{0}) (P T B J A K F : V.obj) : Prop :=
  V.Ordinal K ∧ V.sub A P ∧ LevyGraph V F A K ∧
    ∀ x a, V.atPair F x a → V.mem x B ∨
      (V.mem x T ∧ ∃ y, RankEdge V J A F x a y) ∨
      (¬V.mem x T ∧ ∀ y, V.mem y P → V.atPair J x y → RankEdge V J A F x a y)

def RankOccurs (V : ZFCModel.{0}) (P T B J x a : V.obj) : Prop :=
  ∃ A K F, ReachRank V P T B J A K F ∧ V.atPair F x a

def LeastReachRank (V : ZFCModel.{0}) (P T B J x a : V.obj) : Prop :=
  RankOccurs V P T B J x a ∧ ∀ b, V.mem b a → ¬RankOccurs V P T B J x b

theorem rankOccurs_D (V : ZFCModel.{0}) (P T B J x a : Nat) :
    V.D (fun s => RankOccurs V (s P) (s T) (s B) (s J) (s x) (s a)) := by
  unfold RankOccurs ReachRank RankEdge LevyGraph Sets.Ordinal Sets.isTrans Sets.sub
  sets16410

theorem leastReachRank_D (V : ZFCModel.{0}) (P T B J x a : Nat) :
    V.D (fun s => LeastReachRank V (s P) (s T) (s B) (s J) (s x) (s a)) := by
  unfold LeastReachRank RankOccurs ReachRank RankEdge LevyGraph Sets.Ordinal Sets.isTrans Sets.sub
  sets16410

theorem RankOccurs.ordinal (h : RankOccurs V P T B J x a) : V.Ordinal a := by
  obtain ⟨A,K,F,r,t⟩ := h
  exact ord_mem r.1 (pair_domain r.2.2.1.map t).2

theorem ord_trichotomy_native {a b : V.obj} (u : V.Ordinal a) (w : V.Ordinal b) :
    a = b ∨ V.mem a b ∨ V.mem b a := by
  rcases ord_compare u w with h|h
  · rcases ord_compare w u with k|k
    · exact .inl (V.laws.ext _ _ (fun i => ⟨k i,h i⟩))
    · exact .inr (.inr k)
  · exact .inr (.inl h)

theorem leastReachRank_exists (h : RankOccurs V P T B J x a) :
    ∃ b, LeastReachRank V P T B J x b := by
  obtain ⟨A,K,F,r,t⟩ := h
  obtain ⟨S,s⟩ := V.cut K (push P (push T (push B (push J (V.env x)))))
    (fun f => RankOccurs V (f 1) (f 2) (f 3) (f 4) (f 5) (f 0))
    (rankOccurs_D V 1 2 3 4 5 0)
  change ∀ b, V.mem b S ↔ V.mem b K ∧ RankOccurs V P T B J x b at s
  have m := (s _).mpr ⟨(pair_domain r.2.2.1.map t).2,A,K,F,r,t⟩
  obtain ⟨b,w,min⟩ := V.laws.foundation S (fun e => V.laws.empty_spec _ (e ▸ m))
  obtain ⟨bk,bq⟩ := (s _).mp w
  exact ⟨b,bq,fun c cb q => min c cb ((s _).mpr ⟨r.1.1 _ bk _ cb,q⟩)⟩

theorem LeastReachRank.le_case (h : LeastReachRank V P T B J x a)
    {b : V.obj} (r : RankOccurs V P T B J x b) : a = b ∨ V.mem a b := by
  rcases ord_trichotomy_native h.1.ordinal r.ordinal with e|e|e
  · exact .inl e
  · exact .inr e
  · exact (h.2 _ e r).elim

theorem LeastReachRank.unique (h : LeastReachRank V P T B J x a)
    {b : V.obj} (r : LeastReachRank V P T B J x b) : a = b := by
  exact (h.le_case r.1).resolve_right (fun e => r.2 _ e h.1)

theorem LeastReachRank.step (h : LeastReachRank V P T B J x a) :
    V.mem x B ∨
      (V.mem x T ∧ ∃ y b, V.atPair J x y ∧ LeastReachRank V P T B J y b ∧ V.mem b a) ∨
      (¬V.mem x T ∧ ∀ y, V.mem y P → V.atPair J x y →
        ∃ b, LeastReachRank V P T B J y b ∧ V.mem b a) := by
  obtain ⟨A,K,F,u,r⟩ := h.1
  have lower (y) (e : RankEdge V J A F x a y) :
      ∃ b, LeastReachRank V P T B J y b ∧ V.mem b a := by
    obtain ⟨_,_,c,cF,ca⟩ := e
    have w : RankOccurs V P T B J y c := ⟨A,K,F,u,cF⟩
    obtain ⟨b,l⟩ := leastReachRank_exists w
    have lt := (l.le_case w).elim (fun eq => eq.symm ▸ ca) (fun ba => (ord_mem u.1 (pair_domain u.2.2.1.map r).2).1 _ ca _ ba)
    exact ⟨b,l,lt⟩
  rcases u.2.2.2 _ _ r with k|⟨k,y,p⟩|⟨k,p⟩
  · exact .inl k
  · obtain ⟨b,m,l⟩ := lower _ p
    exact .inr (.inl ⟨k,y,b,p.2.1,m,l⟩)
  · exact .inr (.inr ⟨k,fun y m l => lower _ (p y m l)⟩)

end IU13B2.Dyadic.InternalTree.Loom
