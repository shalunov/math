import IU841Assembly

/-! Actual majorization of a model-coded sequence of tests. The shift
and countable measure estimate are isolated from the set construction. -/
open FirstOrder
namespace IU841.Data
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K L T f B J : M}

/-- The k used for item i at level n is n+i+1. -/
def shift (d : Data M) (J : M) :=
  ∀ n, d.N n → ∀ i, d.N i → ∃ k, d.N k ∧ k ≠ d.z ∧
    (∃ j, d.na n i j ∧ sc j k) ∧
    ∀ p, op n i p → ∀ t, ap J p t ↔ t = k

def pieces (f J n i a : M) :=
  ∃ U p k, ap f i U ∧ op n i p ∧ ap J p k ∧ ap U k a
def combined (f J n r : M) := ∃ i a, pieces f J n i a ∧ E r a
def slot (d : Data M) (L n : M) (A : M → Prop) :=
  ∃ v b, read L (fun x => E x d.C ∧ A x) v ∧ d.eps n b ∧ le v b

/-- A geometric countable union bound on open sections of a sequence.
Here the supplied array f need not consist of tests. -/
def geometric (d : Data M) (L J : M) :=
  ∀ f n y : M, d.N n → n ≠ d.z → E y d.C →
    (∀ i, d.N i → ∃! a, pieces f J n i a) →
    (∀ i a, pieces f J n i a → rel d.word d.word a ∧
      ∃ j k, d.na n i j ∧ sc j k ∧ d.slot L k (fun x => rect a x y)) →
    d.slot L n (fun x => ∃ i a, pieces f J n i a ∧ rect a x y)

theorem boundValues (h : d.ZF) (a : M) :
    ∃ b, ∀ u x y, E u a → ap u x y → E y b := by
  obtain ⟨p,hp⟩ := h.union a
  obtain ⟨q,hq⟩ := h.union p
  obtain ⟨b,hb⟩ := h.union q
  refine ⟨b,?_⟩
  rintro u x y hu ⟨r,hr,i,j,_,hj,hop⟩
  exact (hb y).mpr ⟨j,(hq _).mpr
    ⟨r,(hp r).mpr ⟨u,hu,hr⟩,(hop _).mpr (.inr rfl)⟩,(hj y).mpr (.inr rfl)⟩

theorem hasUnionBound (h : d.ZF) (f : M) :
    ∃ b, ∀ i U k a t, ap f i U → ap U k a → E t a → E t b := by
  obtain ⟨s,hs⟩ := h.pairing f f
  obtain ⟨u,hu⟩ := boundValues h s
  obtain ⟨v,hv⟩ := boundValues h u
  obtain ⟨b,hb⟩ := h.union v
  exact ⟨b,fun i U k a t hi hk ht => (hb _).mpr
    ⟨a,hv U k a (hu f i U ((hs _).mpr (.inl rfl)) hi) hk,ht⟩⟩

theorem combinedDef {α : Type} {x y : (α → M) → M} (f J : M)
    (hx : Form.V x) (hy : Form.V y) :
    Form.P (fun v => combined f J (x v) (y v)) := by
  unfold combined pieces
  apply Form.ex
  apply Form.ex
  apply Form.both
  · apply Form.ex
    apply Form.ex
    apply Form.ex
    exact Form.both (Form.apDef (Form.param _) (Form.varAt _) (Form.varAt _))
      (Form.both (Form.opDef
        (Form.liftV (Form.liftV (Form.liftV (Form.liftV (Form.liftV hx)))))
        (Form.varAt _) (Form.varAt _))
        (Form.both (Form.apDef (Form.param _) (Form.varAt _) (Form.varAt _))
          (Form.apDef (Form.varAt _) (Form.varAt _) (Form.varAt _))))
  · exact Form.mem (Form.liftV (Form.liftV hy)) (Form.varAt _)

theorem levelSequence (h : d.ZF) (f J : M) :
    ∃ U, (∀ n a, ap U n a ↔ d.N n ∧ spec a (combined f J n)) ∧
      fn d.N (fun _ => True) U := by
  obtain ⟨b,hb⟩ := hasUnionBound h f
  obtain ⟨B,hB⟩ := h.power b
  have bound : ∀ n a, d.N n ∧ spec a (combined f J n) → E n d.w ∧ E a B := by
    rintro n a ⟨hn,ha⟩
    refine ⟨hn,(hB a).mpr ?_⟩
    intro t ht
    obtain ⟨i,u,⟨V,_,k,hi,_,_,hk⟩,hu⟩ := (ha _).mp ht
    exact hb _ _ _ _ _ hi hk hu
  obtain ⟨U,hr,hs⟩ := h.graphSet (fun n a => d.N n ∧ spec a (combined f J n))
    (by
      intro α x y hx hy
      apply Form.both (Form.mem hx (Form.param _))
      unfold spec
      apply Form.all
      exact Form.equiv (Form.mem (Form.varAt _) (Form.liftV hy))
        (combinedDef _ _ (Form.liftV hx) (Form.varAt _))) bound
  refine ⟨U,hs,?_,?_⟩
  · intro p hp
    obtain ⟨x,y,hx,_,hop⟩ := hr p hp
    exact ⟨x,y,hx,trivial,hop⟩
  · intro n hn
    have hd : (Set.univ : Set M).Definable₁ Language.graph {t | combined f J n t} :=
      combinedDef f J (Form.param _) (Form.varAt (0 : Fin 1))
    obtain ⟨a,ha⟩ := h.separation _ hd b
    have speca : spec a (combined f J n) := by
      intro t
      refine (ha t).trans ⟨And.right,fun ht => ⟨?_,ht⟩⟩
      obtain ⟨i,u,⟨V,_,k,hi,_,_,hk⟩,hu⟩ := ht
      exact hb _ _ _ _ _ hi hk hu
    exact ⟨a,⟨trivial,(hs _ _).mpr ⟨hn,speca⟩⟩,
      fun u hu => h.unique ((hs _ _).mp hu.2).2 speca⟩

theorem piecesFrom (hj : d.shift J) (hf : fn d.N (d.test L) f)
    {i a n : M} (hn : d.N n) (hp : pieces f J n i a) :
    ∃ U j k, d.N i ∧ ap f i U ∧ d.na n i j ∧ sc j k ∧ k ≠ d.z ∧ ap U k a := by
  obtain ⟨U,p,k,hi,hop,hk,ha⟩ := hp
  have hi' := (apTyped hf.1 hi).1
  obtain ⟨k',_,h0,⟨j,hj',hs⟩,he⟩ := hj n hn i hi'
  obtain rfl := (he _ hop _).mp hk
  exact ⟨U,j,k,hi',hi,hj',hs,h0,ha⟩

theorem piecesUnique (h : d.ZF) (hj : d.shift J) (hf : fn d.N (d.test L) f)
    {n i : M} (hn : d.N n) (hi : d.N i) : ∃! a, pieces f J n i a := by
  obtain ⟨k,hk,_,_,he⟩ := hj n hn i hi
  obtain ⟨U,⟨hu,hU⟩,_⟩ := hf.2 i hi
  obtain ⟨a,⟨_,ha⟩,_⟩ := hu.1.2 k hk
  obtain ⟨p,hop⟩ := h.pairSet n i
  refine ⟨a,⟨U,p,k,hU,hop,(he _ hop _).mpr rfl,ha⟩,?_⟩
  rintro b ⟨V,q,l,hV,hq,hl,hb⟩
  obtain rfl := apUnique hf hU hV
  obtain rfl := (he _ hq _).mp hl
  exact apUnique hu.1 hb ha

theorem combineTests (h : d.ZF) (hj : d.shift J) (gb : d.geometric L J)
    (hf : fn d.N (d.test L) f) : ∃ U, d.test L U ∧ ∀ i V, ap f i V → d.covers U V := by
  obtain ⟨U,hs,hu⟩ := levelSequence h f J
  have typed : ∀ n a, ap U n a → rel d.word d.word a := by
    intro n a ha p hp
    obtain ⟨hn,he⟩ := (hs n a).mp ha
    obtain ⟨i,b,hb,hp'⟩ := (he _).mp hp
    obtain ⟨V,_,k,_,hv,_,_,_,ha'⟩ := piecesFrom hj hf hn hb
    exact (apTyped (apTyped hf.1 hv).2.1.1 ha').2 p hp'
  refine ⟨U,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro p hp
    obtain ⟨n,a,hn,_,hop⟩ := hu.1 p hp
    exact ⟨n,a,hn,typed _ _ ⟨p,hp,hop⟩,hop⟩
  · intro n hn
    obtain ⟨a,⟨_,ha⟩,_⟩ := hu.2 n hn
    exact ⟨a,⟨typed _ _ ha,ha⟩,fun _ hb => apUnique hu hb.2 ha⟩
  · intro n a y ha h0 hy
    obtain ⟨hn,he⟩ := (hs _ _).mp ha
    have eq : (fun x => rect a x y) =
        (fun x => ∃ i b, pieces f J n i b ∧ rect b x y) := by
      apply funext
      intro x
      apply propext
      constructor
      · rintro ⟨s,t,⟨p,hp,hop⟩,hx,hy'⟩
        obtain ⟨i,b,hb,hp'⟩ := (he _).mp hp
        exact ⟨i,b,hb,s,t,⟨p,hp',hop⟩,hx,hy'⟩
      · rintro ⟨i,b,hb,s,t,⟨p,hp,hop⟩,hx,hy'⟩
        exact ⟨s,t,⟨p,(he _).mpr ⟨i,b,hb,hp⟩,hop⟩,hx,hy'⟩
    change d.slot L n (fun x => rect a x y)
    rw [eq]
    apply gb f n y hn h0 hy (fun _ hi => piecesUnique h hj hf hn hi)
    intro i b hb
    obtain ⟨V,j,k,_,hv,hj',hsc,hk,hb'⟩ := piecesFrom hj hf hn hb
    have ht := (apTyped hf.1 hv).2
    exact ⟨(apTyped ht.1.1 hb').2,j,k,hj',hsc,ht.2 k b y hb' hk hy⟩
  · intro i V hv x _ y hy
    obtain ⟨t,hq,ht⟩ := hy
    refine ⟨t,hq,?_⟩
    intro n a ha _
    obtain ⟨hn,he⟩ := (hs _ _).mp ha
    obtain ⟨b,hb,_⟩ := piecesUnique h hj hf hn (apTyped hf.1 hv).1
    obtain ⟨V',_,k,_,hv',_,_,hk,hb'⟩ := piecesFrom hj hf hn hb
    obtain rfl := apUnique hf hv hv'
    obtain ⟨s,u,⟨p,hp,hop⟩,hx,hu'⟩ := ht k b hb' hk
    exact ⟨s,u,⟨p,(he _).mpr ⟨i,b,hb,hp⟩,hop⟩,hx,hu'⟩

def openMap (d : Data M) (L p W : M) :=
  fn (rel d.word d.word) (rel d.word d.word) W ∧
  ∀ a b, ap W a b →
    (∀ x s y, ap p x s → E y d.C → (rect b x y ↔ rect a s y)) ∧
    (∀ y v, E y d.C → read L (fun x => E x d.C ∧ rect a x y) v →
      read L (fun x => E x d.C ∧ rect b x y) v)

theorem inverseTest (h : d.Inputs K) {p W : M}
    (hw : d.openMap L p W) (ht : d.test L T) :
    ∃ V, d.test L V ∧ d.isPull p T V := by
  obtain ⟨s,hs⟩ := h.zf.pairing W W
  obtain ⟨b,hb⟩ := boundValues h.zf s
  let F (i u : M) := ∃ a, ap T i a ∧ ap W a u
  have bound : ∀ i u, F i u → E i d.w ∧ E u b := by
    rintro i u ⟨a,ha,hu⟩
    exact ⟨(apTyped ht.1.1 ha).1,hb W a u ((hs _).mpr (.inl rfl)) hu⟩
  obtain ⟨V,hr,hv⟩ := h.zf.graphSet F (by
    intro α i u hi hu
    unfold F
    apply Form.ex
    exact Form.both (Form.apDef (Form.param _) (Form.liftV hi) (Form.varAt _))
      (Form.apDef (Form.param _) (Form.varAt _) (Form.liftV hu))) bound
  refine ⟨V,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro q hq
    obtain ⟨i,u,hi,_,hop⟩ := hr q hq
    obtain ⟨a,_,hu⟩ := (hv i u).mp ⟨q,hq,hop⟩
    exact ⟨i,u,hi,(apTyped hw.1.1 hu).2,hop⟩
  · intro i hi
    obtain ⟨a,⟨ha,ha'⟩,_⟩ := ht.1.2 i hi
    obtain ⟨u,⟨hu,hu'⟩,_⟩ := hw.1.2 a ha
    refine ⟨u,⟨hu,(hv _ _).mpr ⟨a,ha',hu'⟩⟩,?_⟩
    rintro v ⟨_,hv'⟩
    obtain ⟨c,hc,hc'⟩ := (hv i v).mp hv'
    obtain rfl := apUnique ht.1 ha' hc
    exact apUnique hw.1 hc' hu'
  · intro i u y hu hi hy
    obtain ⟨a,ha,hw'⟩ := (hv i u).mp hu
    obtain ⟨v,c,hv',hc,hle⟩ := ht.2 i a y ha hi hy
    exact ⟨v,c,(hw.2 a u hw').2 y v hy hv',hc,hle⟩
  · intro x t hp y
    constructor
    · rintro ⟨z,hz,hz'⟩
      refine ⟨z,hz,?_⟩
      intro i a ha hi
      obtain ⟨u,⟨_,hu⟩,_⟩ := hw.1.2 a (apTyped ht.1.1 ha).2
      exact ((hw.2 _ _ hu).1 _ _ _ hp (apTyped h.quotientMap.1 hz).1).mp
        (hz' i u ((hv i u).mpr ⟨a,ha,hu⟩) hi)
    · rintro ⟨z,hz,hz'⟩
      refine ⟨z,hz,?_⟩
      intro i u hu hi
      obtain ⟨a,ha,hw'⟩ := (hv i u).mp hu
      exact ((hw.2 _ _ hw').1 _ _ _ hp (apTyped h.quotientMap.1 hz).1).mpr
        (hz' i a ha hi)

/-- Finite-resolution selection. At index i it suffices to attain the best
integer digit at that resolution. Different resolutions may use different
tests, with no consistency or real optimum requirement. -/
def digitChoice (d : Data M) (L K : M) :=
  ∃ f, fn d.N (d.test L) f ∧
    ∀ i, d.N i → ∀ V v x, d.test L V → d.score L K V v → ap v i x →
      ∃ U u y, ap f i U ∧ d.score L K U u ∧ ap u i y ∧ sub x y

structure CodeBasis (d : Data M) (L K : M) : Prop where
  digits : d.digitChoice L K
  unionBudget : ∃ J, d.shift J ∧ d.geometric L J
  split : ∃ p r, d.evenOdd p r
  coordinate : ∀ p r, d.evenOdd p r → ∀ g, g = p ∨ g = r → ∃ W, d.openMap L g W

theorem CodeBasis.operations (a : d.CodeBasis L K) (h : d.Inputs K) :
    d.CodeInputs L K := by
  obtain ⟨f,hf,hmax⟩ := a.digits
  obtain ⟨J,hj,hb⟩ := a.unionBudget
  refine ⟨⟨f,hf,?_⟩,fun _ ht => combineTests h.zf hj hb ht,a.split,?_⟩
  · intro b _ hbound V v hv hs i x z hx hz
    obtain ⟨U,u,y,hu,hs',hy,hxy⟩ :=
      hmax i (apTyped (integralNum hs).1.1 hx).1 V v x hv hs hx
    exact subTrans hxy (hbound i U u hu hs' i y z hy hz)
  · intro p r he g hg T ht
    obtain ⟨W,hw⟩ := a.coordinate p r he g hg
    exact inverseTest h hw ht

end IU841.Data
