import FreeWordLetterInverse16410

/-! An actual inverse graph and GroupCode on the checked normalized
signed-word carrier. The free universal property and norm are not
asserted here. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8500000
set_option maxRecDepth 7100

namespace IU16410.FreeWord
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

def RawInverse (M : ZFCModel.{0}) (op e x y : M.obj) : Prop :=
  ∃ a b, a = M.ordered x y ∧ b = M.ordered y x ∧ M.atPair op a e ∧ M.atPair op b e

theorem dRawInverse (M : ZFCModel.{0}) (op e x y : Nat) :
    M.D (fun s => RawInverse M (s op) (s e) (s x) (s y)) := by
  unfold RawInverse
  apply D.some
  apply D.some
  exact (D.orderedEq M 1 (x+2) (y+2)).both ((D.orderedEq M 0 (y+2) (x+2)).both
    ((D.atPair M (op+2) 1 (e+2)).both (D.atPair M (op+2) 0 (e+2))))

theorem raw_inverse_iff {A W opp D op e x y : M.obj}
    (T : ProductTable M A W opp D op) (hx : M.mem x W) (hy : M.mem y W) :
    RawInverse M op e x y ↔ InversePair M op e x y := by
  constructor
  · rintro ⟨_,_,rfl,rfl,p,q⟩
    exact ⟨map_at T.map p,map_at T.map q⟩
  · rintro ⟨p,q⟩
    exact ⟨_,_,rfl,rfl,p ▸ (T.map.2 _ ((T.domain _).mpr ⟨x,y,hx,hy,rfl⟩)).2,
      q ▸ (T.map.2 _ ((T.domain _).mpr ⟨y,x,hy,hx,rfl⟩)).2⟩

private theorem inverse_product {A S W opp D op x y a b : M.obj}
    (I : Signed M A S opp) (char : ∀ z, M.mem z W ↔ Code M S M.omega opp z)
    (T : ProductTable M S W opp D op)
    (hx : M.mem x W) (hy : M.mem y W) (ha : M.mem a W) (hb : M.mem b W)
    (p : InversePair M op (M.ordered M.empty M.empty) x y)
    (q : InversePair M op (M.ordered M.empty M.empty) a b) :
    InversePair M op (M.ordered M.empty M.empty)
      (M.app op (M.ordered x a)) (M.app op (M.ordered b y)) := by
  let e := M.ordered M.empty M.empty
  let mul a b := M.app op (M.ordered a b)
  have assoc a b c (aW : M.mem a W) (bW : M.mem b W) (cW : M.mem c W) :
      mul (mul a b) c = mul a (mul b c) := normalized_assoc I char T aW bW cW
  change mul (mul x a) (mul b y) = e ∧ mul (mul b y) (mul x a) = e
  constructor
  · calc
      mul (mul x a) (mul b y) = mul x (mul a (mul b y)) :=
        assoc x a _ hx ha (table_value_mem T hb hy)
      _ = mul x (mul (mul a b) y) := congrArg (mul x) (assoc a b y ha hb hy).symm
      _ = mul x (mul e y) := congrArg (fun b => mul x (mul b y)) q.1
      _ = mul x y := congrArg (mul x) (normalized_unit char T hy).1
      _ = e := p.1
  · calc
      mul (mul b y) (mul x a) = mul b (mul y (mul x a)) :=
        assoc b y _ hb hy (table_value_mem T hx ha)
      _ = mul b (mul (mul y x) a) := congrArg (mul b) (assoc y x a hy hx ha).symm
      _ = mul b (mul e a) := congrArg (fun c => mul b (mul c a)) p.2
      _ = mul b a := congrArg (mul b) (normalized_unit char T ha).1
      _ = e := q.2

private theorem inverse_unique {A S W opp D op x y z : M.obj}
    (I : Signed M A S opp) (char : ∀ z, M.mem z W ↔ Code M S M.omega opp z)
    (T : ProductTable M S W opp D op)
    (hx : M.mem x W) (hy : M.mem y W) (hz : M.mem z W)
    (p : InversePair M op (M.ordered M.empty M.empty) x y)
    (q : InversePair M op (M.ordered M.empty M.empty) x z) : y = z := by
  let e := M.ordered M.empty M.empty
  let mul a b := M.app op (M.ordered a b)
  calc
    y = mul e y := (normalized_unit char T hy).1.symm
    _ = mul (mul z x) y := (congrArg (fun c => mul c y) q.2).symm
    _ = mul z (mul x y) := normalized_assoc I char T hz hx hy
    _ = mul z e := congrArg (mul z) p.1
    _ = z := (normalized_unit char T hz).2

private def InvAt (M : ZFCModel.{0}) (W op e u i : M.obj) : Prop :=
  ∃ x y, M.atPair u i x ∧ M.mem y W ∧ RawInverse M op e x y

private theorem dInvAt (M : ZFCModel.{0}) (W op e u i : Nat) :
    M.D (fun s => InvAt M (s W) (s op) (s e) (s u) (s i)) := by
  unfold InvAt
  apply D.some
  apply D.some
  exact (D.atPair M (u+2) (i+2) 1).both ((D.atom M 0 (W+2)).both
    (dRawInverse M (op+2) (e+2) 1 0))

private theorem prev_mem {i n : M.obj} (hn : M.mem n M.omega)
    (h : M.mem (M.succ i) (M.succ n)) : M.mem i n := by
  have il : M.mem i (M.succ i) := (M.mem_succ _ _).mpr (.inr rfl)
  rcases (M.mem_succ _ _).mp h with before|e
  · exact M.omega_ord.2.1 _ hn _ before _ il
  · exact e ▸ il

/-- Every genuine reduced word has its two-sided inverse on the
actual normalized product, by induction on model-internal prefixes. -/
theorem whole_word_inverse {A S W opp D op x : M.obj}
    (I : Signed M A S opp) (char : ∀ z, M.mem z W ↔ Code M S M.omega opp z)
    (T : ProductTable M S W opp D op) (hx : M.mem x W) :
    ∃ y, M.mem y W ∧ InversePair M op (M.ordered M.empty M.empty) x y := by
  let e := M.ordered M.empty M.empty
  have he : M.mem e W := (char _).mpr (empty_code S opp)
  obtain ⟨n,l,ex,hn,L,red⟩ := (char _).mp hx
  obtain ⟨u,U,_⟩ := normalize char L hn
  have all : ∀ i, M.mem i M.omega → M.mem i (M.succ n) → InvAt M W op e u i := by
    refine M.induct (push W (push op (push e (push u (M.env (M.succ n))))))
      (fun s => M.mem (s 0) (s 5) → InvAt M (s 1) (s 2) (s 3) (s 4) (s 0))
      ((ZFCModel.D.atom M 0 5).imp (dInvAt M 1 2 3 4 0)) ?_ ?_
    · intro _
      change InvAt M W op e u M.empty
      have start : M.app u M.empty = e := U.start
      exact ⟨e,e,start ▸ (U.map.2 _ M.laws.infinity.1.1).2,he,
        (raw_inverse_iff T he he).mpr (normalized_unit char T he)⟩
    · intro i hi ih bound
      change M.mem (M.succ i) (M.succ n) at bound
      change M.mem i (M.succ n) → InvAt M W op e u i at ih
      change InvAt M W op e u (M.succ i)
      have iN := prev_mem hn bound
      obtain ⟨w,v,iw,hv,raw⟩ := ih ((M.mem_succ _ _).mpr (.inl iN))
      have hw := (pair_domain U.map iw).2
      have wEq := map_at U.map iw
      have p := (raw_inverse_iff T hw hv).mp raw
      let a := M.app l i
      have aS : M.mem a S := (L.2 _ iN).1
      obtain ⟨f,F,fa,cf⟩ := singleton_word (opp := opp) aS
      obtain ⟨g,G,ga,cg⟩ := singleton_word (opp := opp) (I.map.2 _ aS).1
      have mf := (char _).mpr cf
      have mg := (char _).mpr cg
      have inv_pair := singleton_inverse_pair I char T aS F G fa ga
      have stepOp := product_single_step char T hw F fa
      have actual := U.step L hn iN
      rw [wEq] at actual
      have outW := (U.map.2 _ (M.laws.infinity.1.2 _ hi)).1
      have agree : M.app op (M.ordered w (M.ordered M.one f)) = M.app u (M.succ i) :=
        step_unique ((char _).mp hw) ((char _).mp (table_value_mem T hw mf)) ((char _).mp outW) stepOp actual
      let z := M.app op (M.ordered (M.ordered M.one g) v)
      have hz : M.mem z W := table_value_mem T mg hv
      have both := inverse_product I char T hw hv mf mg p inv_pair
      exact ⟨_,z,(U.map.2 _ (M.laws.infinity.1.2 _ hi)).2,hz,
        (raw_inverse_iff T outW hz).mpr (agree ▸ both)⟩
  obtain ⟨w,y,p,hy,hInv⟩ := all n hn ((M.mem_succ _ _).mpr (.inr rfl))
  have fix := original_reduced_prefix char L L hn hn (fun _ h => h) (fun _ _ => rfl) red U
  have eW : w = x := (map_at U.map p).symm.trans (fix.trans ex.symm)
  exact ⟨y,hy,(raw_inverse_iff T hx hy).mp (eW ▸ hInv)⟩

/-- A genuine internal map of word inverses on the exact word carrier. -/
theorem inverse_table {A S W opp D op : M.obj}
    (I : Signed M A S opp) (char : ∀ z, M.mem z W ↔ Code M S M.omega opp z)
    (T : ProductTable M S W opp D op) :
    ∃ inv, M.Map inv W W ∧ ∀ x, M.mem x W →
      InversePair M op (M.ordered M.empty M.empty) x (M.app inv x) := by
  obtain ⟨inv,h⟩ := M.relate W W (push op (M.env (M.ordered M.empty M.empty)))
    (fun s => RawInverse M (s 2) (s 3) (s 0) (s 1)) (dRawInverse M 5 6 0 1)
  change M.Rel W W inv (RawInverse M op (M.ordered M.empty M.empty)) at h
  obtain ⟨F,read⟩ := Rel.map h (fun x hx => by
    obtain ⟨y,hy,invY⟩ := whole_word_inverse I char T hx
    refine ⟨y,hy,(raw_inverse_iff T hx hy).mpr invY,fun z hz invZ => ?_⟩
    exact inverse_unique I char T hx hz hy ((raw_inverse_iff T hx hz).mp invZ) invY)
  exact ⟨inv,F,fun x hx => (raw_inverse_iff T hx (F.2 _ hx).1).mp (read _ hx)⟩

/-- Bind the original group ABI on the very same signed word objects
and normalized product, not merely an external group interpretation. -/
theorem signed_group_table (A : M.obj) :
    ∃ (S opp : M.obj) (G : GroupCode M) (D : M.obj),
      Signed M A S opp ∧ (∀ t, M.mem t G.carrier ↔ Code M S M.omega opp t) ∧
      ProductTable M S G.carrier opp D G.mul ∧ G.id = M.ordered M.empty M.empty := by
  obtain ⟨S,opp,W,D,op,I,hW,T,he,unit,assoc⟩ := signed_monoid_table A
  obtain ⟨inv,F,hInv⟩ := inverse_table I hW T
  let G : GroupCode M := ⟨W,op,M.ordered M.empty M.empty,inv,he,⟨D,T.domain,T.map⟩,F,
    assoc,unit,fun x hx => And.symm (hInv x hx)⟩
  exact ⟨S,opp,G,D,I,hW,T,rfl⟩

end IU16410.FreeWord
