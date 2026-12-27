import IU13B1Elementary

/-! Internal name valuation need not use an externally well-founded
membership relation. Two certificates agree by Foundation on the set
of first values of disagreement. -/
namespace IU13B1.Large.Emb.Eval
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {L F G D a b x y p : M.obj}

def Child (M : ZFCModel.{u}) (L a b : M.obj) :=
  ∃ p, M.mem p L ∧ M.atPair a b p

def Partial (M : ZFCModel.{u}) (L F : M.obj) :=
  ∀ a x, M.atPair F a x →
    (∀ b, Child M L a b → ∃ y, M.atPair F b y ∧ M.mem y x) ∧
    (∀ y, M.mem y x → ∃ b, Child M L a b ∧ M.atPair F b y)

def Value (M : ZFCModel.{u}) (L a x : M.obj) :=
  ∃ F, Partial M L F ∧ M.atPair F a x

theorem dValue (M : ZFCModel.{u}) (i j k : Nat) :
    M.D (fun s => Value M (s i) (s j) (s k)) := by
  unfold Value Partial Child
  int16410

theorem dSome (M : ZFCModel.{u}) (i j : Nat) :
    M.D (fun s => ∃ x, Value M (s i) (s j) x) := by
  apply D.some
  exact dValue M (i+1) (j+1) 0

theorem Child.inside (h : Child M L a b) (t : M.isTrans D) (ha : M.mem a D) :
    M.mem b D := by
  obtain ⟨p,_,e⟩ := h
  have g := t a ha _ e
  have s := t _ g (M.pair b b) ((M.laws.pair_spec _ _ _).mpr (.inl rfl))
  exact t _ s _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl))

theorem second (h : M.atPair F a x) : M.mem x (M.sUnion (M.sUnion F)) :=
  (M.laws.union_spec _ _).mpr ⟨M.pair a x,(M.laws.union_spec _ _).mpr
    ⟨M.ordered a x,h,(M.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,
    (M.laws.pair_spec _ _ _).mpr (.inr rfl)⟩

theorem Value.unique (v : Value M L a x) (w : Value M L a y) : x = y := by
  obtain ⟨f,hf,u⟩ := v
  obtain ⟨g,hg,r⟩ := w
  obtain ⟨B,q⟩ := M.cut (M.sUnion (M.sUnion f)) (push f (M.env g))
    (fun s => ∃ b z, M.atPair (s 1) b (s 0) ∧ M.atPair (s 2) b z ∧ s 0 ≠ z)
    (by int16410)
  change ∀ x, M.mem x B ↔ M.mem x (M.sUnion (M.sUnion f)) ∧
    ∃ b z, M.atPair f b x ∧ M.atPair g b z ∧ x ≠ z at q
  have mk {a x y : M.obj} (ux : M.atPair f a x) (uy : M.atPair g a y)
      (ne : x ≠ y) : M.mem x B := (q x).mpr ⟨second ux,a,y,ux,uy,ne⟩
  apply Classical.byContradiction
  intro ne
  obtain ⟨z,hz,low⟩ := M.laws.foundation B (nonempty_set (mk u r ne))
  obtain ⟨_,b,t,zf,tg,nt⟩ := (q _).mp hz
  have eq {c m n : M.obj} (mz : M.mem m z) (mf : M.atPair f c m) (ng : M.atPair g c n) :
      m = n := Classical.byContradiction fun h => low _ mz (mk mf ng h)
  apply nt
  apply M.laws.ext
  intro m
  constructor
  · intro mz
    obtain ⟨c,k,mf⟩ := (hf _ _ zf).2 _ mz
    obtain ⟨n,ng,l⟩ := (hg _ _ tg).1 _ k
    rwa [eq mz mf ng]
  · intro mt
    obtain ⟨c,k,mg⟩ := (hg _ _ tg).2 _ mt
    obtain ⟨n,nf,l⟩ := (hf _ _ zf).1 _ k
    rwa [← eq l nf mg]

theorem Value.children (v : Value M L a x) :
    (∀ b, Child M L a b → ∃ y, Value M L b y ∧ M.mem y x) ∧
    (∀ y, M.mem y x → ∃ b, Child M L a b ∧ Value M L b y) := by
  obtain ⟨F,h,p⟩ := v
  constructor
  · intro b k
    obtain ⟨y,t,m⟩ := (h a x p).1 b k
    exact ⟨y,⟨F,h,t⟩,m⟩
  · intro y m
    obtain ⟨b,k,t⟩ := (h a x p).2 y m
    exact ⟨b,k,F,h,t⟩

end IU13B1.Large.Emb.Eval
