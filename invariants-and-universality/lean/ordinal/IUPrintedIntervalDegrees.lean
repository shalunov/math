import IUChapter4DescendantPrefixBank

/-! Address normalization for the actual raw diagrams. -/
universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function MeasureTheory Order
noncomputable section

def parentSpec {a : Ordinal.{u}} {r : Rank a} : Shape r → Option (ParentSpec r)
  | .successor _ _ p => p
  | _ => none

def parentRef {a : Ordinal.{u}} (D : DiagramSpec a) (r : Rank a) (n : ℕ) :
    Option (Rank a × ℕ) :=
  (parentSpec (D.shape r)).map (fun p => (p.rank.1, p.parent n))

/-- A roster address system reads the last symbol of a tree vertex,
selects a canonical default-parent copy, and supplies every symbol
under every parent. Its limit readouts are genuine tree prefixes. -/
structure AddressAtlas {a : Ordinal.{u}} (D : DiagramSpec a) where
  slot : Rank a → ℕ → ℕ
  canon : Rank a → ℕ → ℕ
  readCanon : ∀ r n, slot r (canon r n) = n
  under : ∀ r (p : ParentSpec r), parentSpec (D.shape r) = some p →
    ∀ i n, ∃ j, slot r j = n ∧ parentRef D r j = some (p.rank.1,i)
  canonicalParent : ∀ r n, parentRef D r (canon r n) =
    (parentSpec (D.shape r)).map (fun p => (p.rank.1,canon p.rank.1 0))
  pathSlot : ∀ r hl ladder code, D.shape r = .limit hl ladder code →
    ∀ p : ℕ → ℕ, ∀ n, slot (ladder n).1 (prefixRead n (code n) p) = p n
  pathParentZero : ∀ r hl ladder code, D.shape r = .limit hl ladder code →
    ∀ p : ℕ → ℕ, parentRef D (ladder 0).1 (prefixRead 0 (code 0) p) = none
  pathParentSucc : ∀ r hl ladder code, D.shape r = .limit hl ladder code →
    ∀ p : ℕ → ℕ, ∀ n, parentRef D (ladder (n+1)).1 (prefixRead (n+1) (code (n+1)) p) =
      some ((ladder n).1, prefixRead n (code n) p)

def pathIndexAligned {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u}) : Prop :=
  ∀ r hl ladder code, D.shape r = .limit hl ladder code →
    ∀ n, (ladder n).1.1 = (L.stages r.1 hl n).1

theorem parentRef_rankLt {a : Ordinal.{u}} (D : DiagramSpec a) (r p : Rank a) (i j : ℕ)
    (h : parentRef D r i = some (p,j)) : p.1 < r.1 := by
  unfold parentRef at h
  generalize e : parentSpec (D.shape r) = o at h
  cases o with
  | none => simp at h
  | some q =>
    have e' : q.rank.1 = p := congrArg Prod.fst (Option.some.inj h)
    exact e' ▸ q.rank.2

def ParentAgreement {a : Ordinal.{u}} (D : DiagramSpec a)
    (x y : Diagram D) (r : Rank a) (i j : ℕ) : Prop :=
  match parentRef D r i, parentRef D r j with
  | none, none => True
  | some (p,k), some (q,m) => p = q ∧ vertexEq D x y p k m
  | _,_ => False

theorem parentAgreement_eq {a : Ordinal.{u}} (D : DiagramSpec a)
    (x y : Diagram D) (r : Rank a) (i j : ℕ) :
    ParentAgreement D x y r i j ↔
      parentEq (fun q => vertexEq D x y q.1) (parentSpec (D.shape r)) i j := by
  unfold ParentAgreement parentRef
  generalize parentSpec (D.shape r) = o
  cases o <;> simp [parentEq]

theorem canonical_parent_agreement {a : Ordinal.{u}} (D : DiagramSpec a)
    (At : AddressAtlas D) (x y : Diagram D) (r : Rank a) (i j : ℕ)
    (h : ∀ p : Before r, vertexEq D x y p.1 (At.canon p.1 0) (At.canon p.1 0)) :
    ParentAgreement D x y r (At.canon r i) (At.canon r j) := by
  unfold ParentAgreement
  rw [At.canonicalParent,At.canonicalParent]
  generalize parentSpec (D.shape r) = o
  cases o with
  | none => trivial
  | some p => exact ⟨rfl,h p.rank⟩

/-- Three disjoint kinds of symbols are used: marker, ordinary
copy, and tagged source root. Every ordinary copy is available
for every symbol label. -/
abbrev PlacementSymbol := ℕ ⊕ ((ℕ × List ℕ) ⊕ List ℕ)

def marker (n : ℕ) : PlacementSymbol := .inl n
def ordinary (n : ℕ) (p : List ℕ) : PlacementSymbol := .inr (.inl (n,p))
def root (p : List ℕ) : PlacementSymbol := .inr (.inr p)

instance : Infinite PlacementSymbol :=
  Infinite.of_injective (Sum.inl : ℕ → PlacementSymbol) Sum.inl_injective

def symbolEquiv : PlacementSymbol ≃ ℕ :=
  let e : PlacementSymbol ≃ ℕ := Classical.choice (nonempty_equiv_of_countable)
  e.trans (Equiv.swap (e (marker 0)) 0)

@[simp] theorem symbolEquiv_marker_zero : symbolEquiv (marker 0) = 0 := by
  simp [symbolEquiv]

def tagEquiv : ℕ ⊕ (ℕ ⊕ ℕ) ≃ ℕ :=
  (Equiv.sumCongr (Equiv.refl ℕ) Equiv.natSumNatEquivNat).trans Equiv.natSumNatEquivNat

def symbolTag (L : LadderSystem.{u}) (a r : Ordinal.{u}) : PlacementSymbol → ℕ
  | .inl n => tagEquiv (.inl n)
  | .inr (.inl (n,_)) => tagEquiv (.inr (.inl n))
  | .inr (.inr p) => tagEquiv (.inr (.inr (bankTag L a r p)))

def symbolValue (L : LadderSystem.{u}) (a r : Ordinal.{u}) (x : (FS L a).carrier) :
    PlacementSymbol → (FS L r).carrier
  | .inl _ => (FS L r).point
  | .inr (.inl (_,p)) => bankRead L a r x p
  | .inr (.inr p) => bankRead L a r x p

theorem symbolValue_measurable (L : LadderSystem.{u}) (a r : Ordinal.{u})
    (s : PlacementSymbol) : Measurable (fun x : (FS L a).carrier => symbolValue L a r x s) := by
  rcases s with n | ⟨n,p⟩ | p
  · exact measurable_const
  · exact bankRead_measurable L a r p
  · exact bankRead_measurable L a r p

def SymbolEq (L : LadderSystem.{u}) (a r : Ordinal.{u})
    (x y : (FS L a).carrier) (s t : PlacementSymbol) : Prop :=
  symbolTag L a r s = symbolTag L a r t ∧
    (FS L r).rel (symbolValue L a r x s) (symbolValue L a r y t)

def SymbolRosterEq (L : LadderSystem.{u}) (a r : Ordinal.{u})
    (x y : (FS L a).carrier) : Prop :=
  (∀ s, ∃ t, SymbolEq L a r x y s t) ∧ (∀ t, ∃ s, SymbolEq L a r x y s t)

theorem symbolRoster_eq_bankRoster {L : LadderSystem.{u}} {a r : Ordinal.{u}}
    {x y : (FS L a).carrier} :
    SymbolRosterEq L a r x y ↔ BankRosterEq L a r x y := by
  constructor
  · intro h
    constructor
    · intro p
      obtain ⟨q,ht,hv⟩ := h.1 (root p)
      rcases q with n | ⟨n,q⟩ | q
      · exact (by simpa [root,symbolTag] using tagEquiv.injective ht : False).elim
      · exact (by simpa [root,symbolTag] using tagEquiv.injective ht : False).elim
      · exact ⟨q,by simpa [root,symbolTag] using tagEquiv.injective ht,hv⟩
    · intro q
      obtain ⟨p,ht,hv⟩ := h.2 (root q)
      rcases p with n | ⟨n,p⟩ | p
      · exact (by simpa [root,symbolTag] using tagEquiv.injective ht : False).elim
      · exact (by simpa [root,symbolTag] using tagEquiv.injective ht : False).elim
      · exact ⟨p,by simpa [root,symbolTag] using tagEquiv.injective ht,hv⟩
  · intro h
    constructor
    · rintro (n | ⟨n,p⟩ | p)
      · exact ⟨marker n,rfl,(FS L r).equiv.refl _⟩
      · obtain ⟨q,_,hq⟩ := h.1 p
        exact ⟨ordinary n q,rfl,hq⟩
      · obtain ⟨q,ht,hq⟩ := h.1 p
        exact ⟨root q,congrArg (fun n => tagEquiv (.inr (.inr n))) ht,hq⟩
    · rintro (n | ⟨n,q⟩ | q)
      · exact ⟨marker n,rfl,(FS L r).equiv.refl _⟩
      · obtain ⟨p,_,hp⟩ := h.2 q
        exact ⟨ordinary n p,rfl,hp⟩
      · obtain ⟨p,ht,hp⟩ := h.2 q
        exact ⟨root p,congrArg (fun n => tagEquiv (.inr (.inr n))) ht,hp⟩

def childWord (L : LadderSystem.{u}) (a r : Ordinal.{u}) (p : List ℕ) (n : ℕ) : List ℕ := by
  classical
  exact if bankActive L a r p then p ++ [n] else []

theorem bankClosed_exact {L : LadderSystem.{u}} {a r : Ordinal.{u}}
    (x : (FS L a).carrier) (p : List ℕ) (n : ℕ) :
    bankRead L a ((children L r).rank n) x (childWord L a r p n) =
      (children L r).get n (bankRead L a r x p) := by
  classical
  by_cases hp : bankActive L a r p
  · rw [childWord,ite_eq_left hp]
    let q := p ++ [n]
    have hw : walk L ⟨a,x⟩ q = child L ⟨r,bankRead L a r x p⟩ n := by
      rw [walk_append,← bankValue_eq_walk x hp]
      rfl
    have hq : bankActive L a ((children L r).rank n) q := by
      refine ⟨by simp [q],?_⟩
      exact (congrArg Sigma.fst (walk_equation L a x q)).symm.trans (congrArg Sigma.fst hw)
    exact heq_iff_eq.1 (Sigma.mk.inj ((bankValue_eq_walk x hq).trans hw)).2
  · rw [childWord,ite_eq_right hp, bankValue_default x hp, (children L r).points]
    exact bankValue_default x (fun h => h.1 rfl)

def symbolChildWord (L : LadderSystem.{u}) (a r : Ordinal.{u}) (s : PlacementSymbol) (n : ℕ) :
    List ℕ :=
  match s with
  | .inl _ => []
  | .inr (.inl (_,p)) => childWord L a r p n
  | .inr (.inr p) => childWord L a r p n

theorem symbolChildRead_eq {L : LadderSystem.{u}} {a r : Ordinal.{u}}
    (x : (FS L a).carrier) (s : PlacementSymbol) (label n : ℕ) :
    symbolValue L a ((children L r).rank n) x (ordinary label (symbolChildWord L a r s n)) =
    (children L r).get n (symbolValue L a r x s) := by
  rcases s with k | ⟨k,p⟩ | p
  · change bankRead L a _ x [] = (children L r).get n (FS L r).point
    rw [(children L r).points]
    exact bankValue_default x (fun h => h.1 rfl)
  · exact bankClosed_exact x p n
  · exact bankClosed_exact x p n

def transportCode {A B : Code} (h : A = B) (x : A.carrier) : B.carrier :=
  cast (congrArg Code.carrier h) x

theorem transportCode_measurable {A B : Code} (h : A = B) : Measurable (transportCode h) := by
  subst B
  exact measurable_id

theorem transportCode_eq {A B : Code} (h : A = B) (x y : A.carrier) :
    B.rel (transportCode h x) (transportCode h y) ↔ A.rel x y := by subst B; rfl

def encodedEntry {a source : Ordinal.{u}} (L : LadderSystem.{u}) (D : DiagramSpec a)
    (At : AddressAtlas D) (r : Rank a) (sh : Shape r)
    (s : PlacementSymbol) (x : (FS L source).carrier) : sh.Entry := by
  classical
  cases sh with
  | base h =>
    exact cantorTag (symbolTag L source r.1 s)
      (transportCode ((congrArg (FS L) h).trans (fs_zero L)) (symbolValue L source r.1 x s))
  | successor p _ _ =>
    exact fun i => decide
      (i = At.canon p.1 (symbolEquiv (marker (symbolTag L source r.1 s))) ∨
        ∃ n, i = At.canon p.1 (symbolEquiv (ordinary 0 (symbolChildWord L source r.1 s n))))
  | limit _ _ _ =>
    exact fun n => symbolEquiv
      (ordinary (if n = 0 then symbolTag L source r.1 s else 0) (symbolChildWord L source r.1 s n))

theorem encodedEntry_measurable {a source : Ordinal.{u}} (L : LadderSystem.{u}) (D : DiagramSpec a)
    (At : AddressAtlas D) (r : Rank a) (sh : Shape r) (s : PlacementSymbol) :
    Measurable (encodedEntry (source := source) L D At r sh s) := by
  cases sh with
  | base h =>
    exact (cantorTags.measurable _).comp
      ((transportCode_measurable ((congrArg (FS L) h).trans (fs_zero L))).comp
        (symbolValue_measurable L source r.1 s))
  | successor p h par => exact measurable_const
  | limit h l c => exact measurable_const

def encodeDiagrams {a source : Ordinal.{u}} (L : LadderSystem.{u}) (D : DiagramSpec a)
    (At : AddressAtlas D) (x : (FS L source).carrier) : Diagram D :=
  fun r i => encodedEntry L D At r (D.shape r) (symbolEquiv.symm (At.slot r i)) x

theorem encodeDiagrams_measurable {a source : Ordinal.{u}} (L : LadderSystem.{u}) (D : DiagramSpec a)
    (At : AddressAtlas D) : Measurable (encodeDiagrams (source := source) L D At) :=
  measurable_pi_iff.2 fun r => measurable_pi_iff.2 fun i => encodedEntry_measurable (source := source) L D At r _ (symbolEquiv.symm (At.slot r i))

theorem symbolChildAt_eq {L : LadderSystem.{u}} {source r q : Ordinal.{u}}
    (x : (FS L source).carrier) (s : PlacementSymbol) (n label : ℕ)
    (e : (children L r).rank n = q) :
    (⟨q,symbolValue L source q x (ordinary label (symbolChildWord L source r s n))⟩ : TypedValue L) =
      child L ⟨r,symbolValue L source r x s⟩ n := by
  subst q
  exact Sigma.ext rfl (heq_of_eq (symbolChildRead_eq x s label n))

theorem markerEq {L : LadderSystem.{u}} {source r : Ordinal.{u}} {x y : (FS L source).carrier}
    {n m : ℕ} : SymbolEq L source r x y (marker n) (marker m) ↔ n = m := by
  constructor
  · intro h
    exact Sum.inl.inj (tagEquiv.injective h.1)
  · rintro rfl
    exact ⟨rfl,(FS L r).equiv.refl _⟩

theorem noMarkerOrdinary {L : LadderSystem.{u}} {source r : Ordinal.{u}}
    {x y : (FS L source).carrier} {j k : ℕ} {p : List ℕ} :
    ¬ SymbolEq L source r x y (marker j) (ordinary k p) := by
  intro h
  have h' : (Sum.inl j : ℕ ⊕ (ℕ ⊕ ℕ)) = Sum.inr (Sum.inl k) := tagEquiv.injective h.1
  simp at h'

theorem noOrdinaryMarker {L : LadderSystem.{u}} {source r : Ordinal.{u}}
    {x y : (FS L source).carrier} {j k : ℕ} {p : List ℕ} :
    ¬ SymbolEq L source r x y (ordinary j p) (marker k) := by
  intro h
  have h' : (Sum.inr (Sum.inl j) : ℕ ⊕ (ℕ ⊕ ℕ)) = Sum.inl k := tagEquiv.injective h.1
  simp at h'

theorem encodedSuccessorComparison {a source : Ordinal.{u}} (L : LadderSystem.{u})
    (D : DiagramSpec a) (At : AddressAtlas D) {r : Rank a} (p : Before r)
    (e : p.1.1 + 1 = r.1) (pa : Option (ParentSpec r))
    (x y : (FS L source).carrier) (s t : PlacementSymbol) (V : ℕ → ℕ → Prop)
    (hV : ∀ u v, V (At.canon p.1 (symbolEquiv u)) (At.canon p.1 (symbolEquiv v)) ↔
      SymbolEq L source p.1.1 x y u v) :
    neighborEq V (encodedEntry L D At r (.successor p e pa) s x)
      (encodedEntry L D At r (.successor p e pa) t y) ↔ SymbolEq L source r.1 x y s t := by
  let head (s : PlacementSymbol) := At.canon p.1 (symbolEquiv (marker (symbolTag L source r.1 s)))
  let body (s : PlacementSymbol) n :=
    At.canon p.1 (symbolEquiv (ordinary 0 (symbolChildWord L source r.1 s n)))
  have H (s : PlacementSymbol) (x : (FS L source).carrier) (i : ℕ) :
      encodedEntry L D At r (.successor p e pa) s x i = true ↔
        i = head s ∨ ∃ n, i = body s n := by simp only [encodedEntry, decide_eq_true_eq]; rfl
  have rankEq (n) : (children L r.1).rank n = p.1.1 :=
    (congrArg (fun q => (children L q).rank n) e.symm).trans (childSuccRank L p.1.1 n)
  have tags (n m) : (children L r.1).tag n = (children L r.1).tag m := by
    rw [← e,childSuccTag,childSuccTag]
  have pos : 0 < r.1 := by rw [← e]; exact zero_le.trans_lt (by
    simpa only [Order.succ_eq_add_one] using Order.lt_succ p.1.1)
  have hh : V (head s) (head t) ↔ symbolTag L source r.1 s = symbolTag L source r.1 t :=
    (hV _ _).trans markerEq
  have hb (n m) : V (body s n) (body t m) ↔
      SameValue L (child L ⟨r.1,symbolValue L source r.1 x s⟩ n)
        (child L ⟨r.1,symbolValue L source r.1 y t⟩ m) := by
    change V (At.canon p.1 (symbolEquiv (ordinary 0 (symbolChildWord L source r.1 s n))))
      (At.canon p.1 (symbolEquiv (ordinary 0 (symbolChildWord L source r.1 t m)))) ↔ _
    rw [hV,← symbolChildAt_eq x s n 0 (rankEq n),
      ← symbolChildAt_eq y t m 0 (rankEq m),sameValue_of_sameRank]
    exact ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩
  have noHb (m) : ¬ V (head s) (body t m) :=
    fun h => noMarkerOrdinary ((hV _ _).1 h)
  have noBh (n) : ¬ V (body s n) (head t) :=
    fun h => noOrdinaryMarker ((hV _ _).1 h)
  constructor
  · intro ⟨hxy,hyx⟩
    have htag : symbolTag L source r.1 s = symbolTag L source r.1 t := by
      obtain ⟨j,hj,h⟩ := hxy (head s) ((H s x _).2 (Or.inl rfl))
      rcases (H t y _).1 hj with rfl | ⟨m,rfl⟩
      · exact hh.1 h
      · exact (noHb _ h).elim
    refine ⟨htag, (children L r.1).reflect pos _ _ ?_ ?_⟩
    · intro n
      obtain ⟨j,hj,h⟩ := hxy (body s n) ((H s x _).2 (Or.inr ⟨n,rfl⟩))
      rcases (H t y _).1 hj with rfl | ⟨m,rfl⟩
      · exact (noBh _ h).elim
      · exact ⟨m,tags n m,(hb n m).1 h⟩
    · intro m
      obtain ⟨i,hi,h⟩ := hyx (body t m) ((H t y _).2 (Or.inr ⟨m,rfl⟩))
      rcases (H s x _).1 hi with rfl | ⟨n,rfl⟩
      · exact (noHb _ h).elim
      · exact ⟨n,tags n m,(hb n m).1 h⟩
  · intro hs
    constructor
    · intro i hi
      rcases (H s x _).1 hi with rfl | ⟨n,rfl⟩
      · exact ⟨head t,(H t y _).2 (Or.inl rfl),hh.2 hs.1⟩
      · obtain ⟨m,_,hm⟩ := (children L r.1).forth _ _ hs.2 n
        exact ⟨body t m,(H t y _).2 (Or.inr ⟨m,rfl⟩),(hb n m).2 hm⟩
    · intro j hj
      rcases (H t y _).1 hj with rfl | ⟨m,rfl⟩
      · exact ⟨head s,(H s x _).2 (Or.inl rfl),hh.2 hs.1⟩
      · obtain ⟨n,_,hn⟩ := (children L r.1).forth _ _ ((FS L r.1).equiv.symm hs.2) m
        exact ⟨body s n,(H s x _).2 (Or.inr ⟨n,rfl⟩),(hb n m).2 (sameValue_symm hn)⟩

theorem childLimitRank (L : LadderSystem.{u}) (r : Ordinal.{u}) (h : IsSuccLimit r) (n : ℕ) :
    (children L r).rank n = (L.stages r h n).1 := by
  rw [children, Ordinal.limitRecOn_limit _ _ _ _ h, changeChild_rank]
  rfl

theorem ordinaryEq {L : LadderSystem.{u}} {source r : Ordinal.{u}}
    {x y : (FS L source).carrier} {n m : ℕ} {p q : List ℕ} :
    SymbolEq L source r x y (ordinary n p) (ordinary m q) ↔
      n = m ∧ (FS L r).rel (bankRead L source r x p) (bankRead L source r y q) := by
  constructor
  · intro h
    exact ⟨Sum.inl.inj (Sum.inr.inj (tagEquiv.injective h.1)),h.2⟩
  · rintro ⟨rfl,h⟩
    exact ⟨rfl,h⟩

theorem encodedLimitComparison {a source : Ordinal.{u}} (L : LadderSystem.{u})
    (D : DiagramSpec a) (At : AddressAtlas D) (hAlign : pathIndexAligned D L)
    {r : Rank a} (hl : IsSuccLimit r.1) (ladder : ℕ → Before r)
    (code : ∀ n, (Fin (n+1) → ℕ) ≃ ℕ) (e : D.shape r = .limit hl ladder code)
    (x y : (FS L source).carrier) (s t : PlacementSymbol)
    (hV : ∀ n i j,
      vertexEq D (encodeDiagrams L D At x) (encodeDiagrams L D At y) (ladder n).1 i j ↔
        SymbolEq L source (ladder n).1.1 x y
          (symbolEquiv.symm (At.slot (ladder n).1 i)) (symbolEquiv.symm (At.slot (ladder n).1 j)) ∧
        ParentAgreement D (encodeDiagrams L D At x) (encodeDiagrams L D At y) (ladder n).1 i j) :
    (∀ n, vertexEq D (encodeDiagrams L D At x) (encodeDiagrams L D At y) (ladder n).1
      (prefixRead n (code n) (encodedEntry L D At r (.limit hl ladder code) s x))
      (prefixRead n (code n) (encodedEntry L D At r (.limit hl ladder code) t y))) ↔
      SymbolEq L source r.1 x y s t := by
  let u := encodedEntry L D At r (.limit hl ladder code) s x
  let v := encodedEntry L D At r (.limit hl ladder code) t y
  let U := encodeDiagrams L D At x
  let V := encodeDiagrams L D At y
  let label (q : PlacementSymbol) (n : ℕ) := if n = 0 then symbolTag L source r.1 q else 0
  let i (n : ℕ) := prefixRead n (code n) u
  let j (n : ℕ) := prefixRead n (code n) v
  change (∀ n, vertexEq D U V (ladder n).1 (i n) (j n)) ↔ _
  have rankEq (n) : (children L r.1).rank n = (ladder n).1.1 :=
    (childLimitRank L r.1 hl n).trans (hAlign r hl ladder code e n).symm
  have childCode (n) :
      SymbolEq L source (ladder n).1.1 x y
        (symbolEquiv.symm (At.slot (ladder n).1 (i n)))
        (symbolEquiv.symm (At.slot (ladder n).1 (j n))) ↔
      label s n = label t n ∧ SameValue L (child L ⟨r.1,symbolValue L source r.1 x s⟩ n)
        (child L ⟨r.1,symbolValue L source r.1 y t⟩ n) := by
    change SymbolEq L source (ladder n).1.1 x y
      (symbolEquiv.symm (At.slot (ladder n).1 (prefixRead n (code n) u)))
      (symbolEquiv.symm (At.slot (ladder n).1 (prefixRead n (code n) v))) ↔ _
    rw [At.pathSlot r hl ladder code e u n,At.pathSlot r hl ladder code e v n]
    change SymbolEq L source (ladder n).1.1 x y
      (symbolEquiv.symm (symbolEquiv (ordinary (label s n) (symbolChildWord L source r.1 s n))))
      (symbolEquiv.symm (symbolEquiv (ordinary (label t n) (symbolChildWord L source r.1 t n)))) ↔ _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,ordinaryEq,
      ← symbolChildAt_eq x s n (label s n) (rankEq n),
      ← symbolChildAt_eq y t n (label t n) (rankEq n),sameValue_of_sameRank]
    rfl
  constructor
  · intro h
    have hh (n) := (childCode n).1 ((hV n _ _).1 (h n)).1
    have htag : symbolTag L source r.1 s = symbolTag L source r.1 t := by
      simpa only [label,ite_eq_left rfl] using (hh 0).1
    refine ⟨htag,(children L r.1).reflect hl.pos _ _ ?_ ?_⟩
    · exact fun n => ⟨n,rfl,(hh n).2⟩
    · exact fun n => ⟨n,rfl,(hh n).2⟩
  · intro hs
    have hh (n) : SameValue L (child L ⟨r.1,symbolValue L source r.1 x s⟩ n)
        (child L ⟨r.1,symbolValue L source r.1 y t⟩ n) := by
      obtain ⟨m,hm,hrel⟩ := (children L r.1).forth _ _ hs.2 n
      rw [childLimitTag L _ hl,childLimitTag L _ hl] at hm
      subst m
      exact hrel
    have sym (n) := (childCode n).2 ⟨by simp [label,hs.1],hh n⟩
    intro n
    induction n with
    | zero =>
      refine (hV 0 _ _).2 ⟨sym 0,?_⟩
      change ParentAgreement D U V (ladder 0).1
        (prefixRead 0 (code 0) u) (prefixRead 0 (code 0) v)
      unfold ParentAgreement
      rw [At.pathParentZero r hl ladder code e u,At.pathParentZero r hl ladder code e v]
      trivial
    | succ n ih =>
      refine (hV (n+1) _ _).2 ⟨sym (n+1),?_⟩
      change ParentAgreement D U V (ladder (n+1)).1
        (prefixRead (n+1) (code (n+1)) u) (prefixRead (n+1) (code (n+1)) v)
      unfold ParentAgreement
      rw [At.pathParentSucc r hl ladder code e u n,At.pathParentSucc r hl ladder code e v n]
      exact ⟨rfl,ih⟩

theorem encodeVertexNormalForm {a source : Ordinal.{u}} (L : LadderSystem.{u}) (D : DiagramSpec a)
    (At : AddressAtlas D) (hAlign : pathIndexAligned D L) (x y : (FS L source).carrier) :
    ∀ r : Rank a,
      (∀ i j, vertexEq D (encodeDiagrams L D At x) (encodeDiagrams L D At y) r i j ↔
        SymbolEq L source r.1 x y (symbolEquiv.symm (At.slot r i)) (symbolEquiv.symm (At.slot r j)) ∧
        ParentAgreement D (encodeDiagrams L D At x) (encodeDiagrams L D At y) r i j) ∧
      (∀ s t, vertexEq D (encodeDiagrams L D At x) (encodeDiagrams L D At y) r
        (At.canon r (symbolEquiv s)) (At.canon r (symbolEquiv t)) ↔
        SymbolEq L source r.1 x y s t) := by
  have wf : WellFounded (fun r s : Rank a => r.1 < s.1) := InvImage.wf Subtype.val wellFounded_lt
  intro r
  induction r using wf.induction with
  | h r ih =>
    let u := encodeDiagrams L D At x
    let v := encodeDiagrams L D At y
    have Hr (i j) : vertexEq D u v r i j ↔
        SymbolEq L source r.1 x y (symbolEquiv.symm (At.slot r i)) (symbolEquiv.symm (At.slot r j)) ∧
        ParentAgreement D u v r i j := by
      let s := symbolEquiv.symm (At.slot r i)
      let t := symbolEquiv.symm (At.slot r j)
      change vertexEq D u v r i j ↔ SymbolEq L source r.1 x y s t ∧ ParentAgreement D u v r i j
      rw [vertexEq_unfold]
      change shapeEq (D.shape r) (fun q => vertexEq D u v q.1)
        (encodedEntry L D At r (D.shape r) s x)
        (encodedEntry L D At r (D.shape r) t y) i j ↔
        SymbolEq L source r.1 x y s t ∧ ParentAgreement D u v r i j
      cases E : D.shape r with
      | base hzero =>
        have hp : ParentAgreement D u v r i j := by
          rw [parentAgreement_eq,E]
          trivial
        rw [and_iff_left hp]
        let eq := (congrArg (FS L) hzero).trans (fs_zero L)
        change cantorTag (symbolTag L source r.1 s) (transportCode eq (symbolValue L source r.1 x s)) =
          cantorTag (symbolTag L source r.1 t) (transportCode eq (symbolValue L source r.1 y t)) ↔ _
        exact (cantorTags.compare _ _ _ _).trans
          (and_congr_right fun _ => transportCode_eq eq _ _)
      | successor p e pa =>
        have hp : ParentAgreement D u v r i j ↔
            parentEq (fun q => vertexEq D u v q.1) pa i j := by
          rw [parentAgreement_eq,E]
          rfl
        exact and_congr (encodedSuccessorComparison L D At p e pa x y s t
          (vertexEq D u v p.1) (ih p.1 p.2).2) hp.symm
      | limit hl ladder code =>
        have hp : ParentAgreement D u v r i j := by
          rw [parentAgreement_eq,E]
          trivial
        rw [and_iff_left hp]
        exact encodedLimitComparison L D At hAlign hl ladder code E x y s t
          (fun n => (ih (ladder n).1 (ladder n).2).1)
    refine ⟨Hr,fun s t => ?_⟩
    rw [Hr,At.readCanon,At.readCanon,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    have hp : ParentAgreement D u v r (At.canon r (symbolEquiv s)) (At.canon r (symbolEquiv t)) :=
      canonical_parent_agreement D At u v r _ _ (fun p => by
        rw [← symbolEquiv_marker_zero]
        exact (ih p.1 p.2).2 (marker 0) (marker 0) |>.2
          ⟨rfl,(FS L p.1.1).equiv.refl _⟩)
    exact and_iff_left hp

theorem bankRosterForthToRaw {a source : Ordinal.{u}} (L : LadderSystem.{u}) (D : DiagramSpec a)
    (At : AddressAtlas D) (hAlign : pathIndexAligned D L) (b : Ordinal.{u}) (hb : b ≤ source)
    {x y : (FS L source).carrier} (hB : BankPrefix L source b x y) :
    ∀ r : Rank a, r.1 < b → ∀ i, ∃ j,
      vertexEq D (encodeDiagrams L D At x) (encodeDiagrams L D At y) r i j := by
  have wf : WellFounded (fun r s : Rank a => r.1 < s.1) := InvImage.wf Subtype.val wellFounded_lt
  intro r
  induction r using wf.induction with
  | h r ih =>
    intro hr i
    have hn := encodeVertexNormalForm L D At hAlign x y r
    obtain ⟨t,ht⟩ := (symbolRoster_eq_bankRoster.2 (hB ⟨r.1,hr.trans_le hb⟩ hr)).1
      (symbolEquiv.symm (At.slot r i))
    cases E : parentSpec (D.shape r) with
    | none =>
      refine ⟨At.canon r (symbolEquiv t), (hn.1 _ _).2 ⟨?_,?_⟩⟩
      · rw [At.readCanon,Equiv.symm_apply_apply]
        exact ht
      · unfold ParentAgreement
        rw [At.canonicalParent,E]
        unfold parentRef
        rw [E]
        trivial
    | some p =>
      obtain ⟨j₀,hj₀⟩ := ih p.rank.1 p.rank.2 (p.rank.2.trans hr) (p.parent i)
      obtain ⟨j,hj,hp⟩ := At.under r p E j₀ (symbolEquiv t)
      refine ⟨j,(hn.1 _ _).2 ⟨?_,?_⟩⟩
      · rw [hj,Equiv.symm_apply_apply]
        exact ht
      · unfold ParentAgreement
        rw [hp]
        unfold parentRef
        rw [E]
        exact ⟨rfl,hj₀⟩

/-- Address normalization preserves and reflects the entire sequence of
prefix kernels, including paths with varying earlier parents. -/
theorem encodePreservesPrefix {a source : Ordinal.{u}} (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (D : DiagramSpec a) (At : AddressAtlas D)
    (hAlign : pathIndexAligned D L) (b : Ordinal.{u}) (hb : b ≤ source) (hs : source ≤ a) (x y : (FS L source).carrier) :
    BankPrefix L source b x y ↔ Prefix D b (encodeDiagrams L D At x) (encodeDiagrams L D At y) := by
  constructor
  · intro hb' r hr
    refine ⟨bankRosterForthToRaw L D At hAlign b hb hb' r hr, fun j => ?_⟩
    obtain ⟨i,hi⟩ := bankRosterForthToRaw L D At hAlign b hb
      ((bankPrefixEquiv L source b).symm hb') r hr j
    have h' : VertexComparison D id r (encodeDiagrams L D At y,j) (encodeDiagrams L D At x,i) := hi
    exact ⟨i,(readsFullVertex L hc D r).equivalence.symm h'⟩
  · intro hD r hr
    let q : Rank a := ⟨r.1,r.2.trans_le hs⟩
    have h := hD q hr
    have hn := (encodeVertexNormalForm L D At hAlign x y q).1
    apply symbolRoster_eq_bankRoster.1
    constructor
    · intro s
      obtain ⟨j,hj⟩ := h.1 (At.canon q (symbolEquiv s))
      have ht := ((hn _ _).1 hj).1
      rw [At.readCanon,Equiv.symm_apply_apply] at ht
      exact ⟨_,ht⟩
    · intro t
      obtain ⟨i,hi⟩ := h.2 (At.canon q (symbolEquiv t))
      have ht := ((hn _ _).1 hi).1
      rw [At.readCanon,Equiv.symm_apply_apply] at ht
      exact ⟨_,ht⟩

/-- Unanchored lower J_b <= P_b on a larger printed tower. -/
theorem rawPrefixLowerOfAddressAtlas {a b : Ordinal.{u}} (L : LadderSystem.{u})
    (hbpos : 0 < b) (hb : b ≤ a) (hc : Countable (Iio a))
    (D : DiagramSpec a) (At : AddressAtlas D) (hAlign : pathIndexAligned D L) :
    ∃ f : (FS L b).carrier → Diagram D, Measurable f ∧
      ∀ x y, (FS L b).rel x y ↔ Prefix D b (f x) (f y) :=
  ⟨encodeDiagrams L D At,encodeDiagrams_measurable L D At,fun x y =>
    ((bankPrefix_top hbpos x y).symm).trans
      (encodePreservesPrefix L hc D At hAlign b le_rfl hb x y)⟩

theorem rawJumpLowerOfAddressAtlas {a : Ordinal.{u}} (L : LadderSystem.{u})
    (ha : 0 < a) (hc : Countable (Iio a)) (D : DiagramSpec a) (At : AddressAtlas D)
    (hAlign : pathIndexAligned D L) :
    ∃ f : (FS L a).carrier → Diagram D, Measurable f ∧
      ∀ x y, (FS L a).rel x y ↔ Prefix D a (f x) (f y) :=
  rawPrefixLowerOfAddressAtlas L ha le_rfl hc D At hAlign

/-- Literal roster charts. At depth d+1 the address is a word of that
length, with a fixed enumeration. -/
inductive NodeChart {a : Ordinal.{u}} (r : Rank a) where
  | plain
  | first (code : (Fin 1 → ℕ) ≃ ℕ)
  | later (d : ℕ) (p : Before r) (code : (Fin (d+2) → ℕ) ≃ ℕ)
      (oldCode : (Fin (d+1) → ℕ) ≃ ℕ)

def NodeChart.slot {a : Ordinal.{u}} {r : Rank a} : NodeChart r → ℕ → ℕ
  | .plain, i => i
  | .first code, i => code.symm i (Fin.last 0)
  | .later d _ code _, i => code.symm i (Fin.last (d+1))

def NodeChart.canon {a : Ordinal.{u}} {r : Rank a} : NodeChart r → ℕ → ℕ
  | .plain, i => i
  | .first code, i => code (Fin.snoc (fun _ : Fin 0 => 0) i)
  | .later d _ code _, i => code (Fin.snoc (fun _ : Fin (d+1) => 0) i)

def NodeChart.parent {a : Ordinal.{u}} {r : Rank a} : NodeChart r → Option (ParentSpec r)
  | .plain => none
  | .first _ => none
  | .later _ p code oldCode => some ⟨p,fun i => oldCode (Fin.init (code.symm i))⟩

theorem NodeChart.readCanon {a : Ordinal.{u}} {r : Rank a} (N : NodeChart r) (n : ℕ) :
    N.slot (N.canon n) = n := by
  cases N with
  | plain => rfl
  | first code =>
    change code.symm (code (Fin.snoc (fun _ : Fin 0 => 0) n)) (Fin.last 0) = n
    rw [Equiv.symm_apply_apply,Fin.snoc_last]
  | later d p code oldCode => simp [NodeChart.slot,NodeChart.canon]

theorem snoc_zero_word (n : ℕ) :
    Fin.snoc (fun _ : Fin n => (0 : ℕ)) 0 = (fun _ : Fin (n+1) => 0) := by
  funext i
  exact Fin.lastCases (by simp) (fun j => by simp) i

/-- Literal address consistency. The zero-word equality follows when
the previous chart uses the same word enumeration. Ladder charts are
the same full tree at successive depths with its usual prefix parent. -/
structure LiteralAddressData {a : Ordinal.{u}} (D : DiagramSpec a) where
  node : ∀ r : Rank a, NodeChart r
  nodeParent : ∀ r, parentSpec (D.shape r) = (node r).parent
  prevZero : ∀ r d p code oldCode, node r = .later d p code oldCode →
    (node p.1).canon 0 = oldCode (fun _ => 0)
  limitZero : ∀ r hl ladder code, D.shape r = .limit hl ladder code →
    node (ladder 0).1 = .first (code 0)
  limitLater : ∀ r hl ladder code, D.shape r = .limit hl ladder code → ∀ n,
    ∃ h : (ladder n).1.1 < (ladder (n+1)).1.1,
      node (ladder (n+1)).1 = .later n ⟨(ladder n).1,h⟩ (code (n+1)) (code n)

def LiteralAddressData.atlas {a : Ordinal.{u}} {D : DiagramSpec a} (F : LiteralAddressData D) :
    AddressAtlas D where
  slot := fun r => (F.node r).slot
  canon := fun r => (F.node r).canon
  readCanon := fun r => (F.node r).readCanon
  under := by
    intro r p hp i n
    rw [F.nodeParent] at hp
    cases E : F.node r with
    | plain => simp [E,NodeChart.parent] at hp
    | first code => simp [E,NodeChart.parent] at hp
    | later d q code oldCode =>
      have he : (⟨q,fun j => oldCode (Fin.init (code.symm j))⟩ : ParentSpec r) = p :=
        Option.some.inj (by simpa only [E,NodeChart.parent] using hp)
      subst p
      let j := code (Fin.snoc (oldCode.symm i) n)
      refine ⟨j,?_,?_⟩
      · simp [NodeChart.slot,j]
      · simp [parentRef,F.nodeParent,E,NodeChart.parent,j]
  canonicalParent := by
    intro r n
    rw [F.nodeParent]
    unfold parentRef
    rw [F.nodeParent]
    cases E : F.node r with
    | plain => simp [NodeChart.parent]
    | first code => simp [NodeChart.parent]
    | later d q code oldCode =>
      simp only [NodeChart.canon,NodeChart.parent, Option.map_some,
        Equiv.symm_apply_apply, Fin.init_snoc]
      change some (q.1,oldCode (fun _ => 0)) = some (q.1,(F.node q.1).canon 0)
      rw [F.prevZero r d q code oldCode E]
  pathSlot := by
    intro r hl ladder code e p n
    cases n with
    | zero =>
      rw [F.limitZero r hl ladder code e]
      simp only [NodeChart.slot,prefixRead,Equiv.symm_apply_apply]
      rfl
    | succ n =>
      obtain ⟨h,hn⟩ := F.limitLater r hl ladder code e n
      rw [hn]
      simp only [NodeChart.slot,prefixRead,Equiv.symm_apply_apply]
      rfl
  pathParentZero := by
    intro r hl ladder code e p
    simp only [parentRef,F.nodeParent,F.limitZero r hl ladder code e,NodeChart.parent,Option.map_none]
  pathParentSucc := by
    intro r hl ladder code e p n
    obtain ⟨h,hn⟩ := F.limitLater r hl ladder code e n
    simp only [parentRef,F.nodeParent,hn,NodeChart.parent,Option.map_some,prefixRead,
      Equiv.symm_apply_apply]
    rfl

theorem rawJumpLowerLiteral {a : Ordinal.{u}} (L : LadderSystem.{u})
    (ha : 0 < a) (hc : Countable (Iio a)) (D : DiagramSpec a) (F : LiteralAddressData D)
    (hAlign : pathIndexAligned D L) :
    ∃ f : (FS L a).carrier → Diagram D, Measurable f ∧
      ∀ x y, (FS L a).rel x y ↔ Prefix D a (f x) (f y) :=
  rawJumpLowerOfAddressAtlas L ha hc D F.atlas hAlign

/-- The two combinatorial properties of the book's separated ladders
used to make the raw diagram. The additional spacing by multiples of
three is not needed for the unanchored degree computation. -/
structure PrintedSchedule (L : LadderSystem.{u}) (a : Ordinal.{u}) where
  successors : ∀ (r : Rank a) (hl : IsSuccLimit r.1) n,
    ∃ p, p + 1 = (L.stages r.1 hl n).1
  disjoint : ∀ (r s : Rank a) (hr : IsSuccLimit r.1) (hs : IsSuccLimit s.1) n m,
    (L.stages r.1 hr n).1 = (L.stages s.1 hs m).1 → r = s ∧ n = m
  words : ∀ (_r : Rank a) (n : ℕ), (Fin (n+1) → ℕ) ≃ ℕ

structure Occurrence {a : Ordinal.{u}} (L : LadderSystem.{u}) (r : Rank a) where
  limit : Rank a
  isLimit : IsSuccLimit limit.1
  index : ℕ
  atRank : (L.stages limit.1 isLimit index).1 = r.1

theorem PrintedSchedule.occurrenceSubsingleton {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) : Subsingleton (Occurrence L r) := by
  constructor
  rintro ⟨s,hs,n,hn⟩ ⟨t,ht,m,hm⟩
  obtain ⟨e,f⟩ := S.disjoint s t hs ht n m (hn.trans hm.symm)
  subst t
  subst m
  rfl

def scheduleLadder {a : Ordinal.{u}} (L : LadderSystem.{u}) (s : Rank a) (hs : IsSuccLimit s.1)
    (n : ℕ) : Before s :=
  ⟨⟨(L.stages s.1 hs n).1, show (L.stages s.1 hs n).1 < a from
      lt_trans (show (L.stages s.1 hs n).1 < s.1 from (L.stages s.1 hs n).2)
        (show s.1 < a from s.2)⟩,(L.stages s.1 hs n).2⟩

def occurrenceChart {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    {r : Rank a} (o : Occurrence L r) : NodeChart r := by
  rcases o with ⟨s,hs,n,hn⟩
  cases n with
  | zero => exact .first (S.words s 0)
  | succ n =>
    have h' : (L.stages s.1 hs n).1 < r.1 :=
      (show (L.stages s.1 hs n).1 < (L.stages s.1 hs (n+1)).1
          from L.increasing s.1 hs (Nat.lt_succ_self n)).trans_eq hn
    let p : Before r := ⟨(scheduleLadder L s hs n).1,h'⟩
    exact .later n p (S.words s (n+1)) (S.words s n)

def scheduleNode {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (r : Rank a) : NodeChart r := by
  classical
  exact if h : Nonempty (Occurrence L r) then occurrenceChart S (Classical.choice h) else .plain

theorem scheduleNode_occurrence {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    {r : Rank a} (o : Occurrence L r) : scheduleNode S r = occurrenceChart S o := by
  classical
  unfold scheduleNode
  rw [dite_eq_left (show Nonempty (Occurrence L r) from ⟨o⟩)]
  exact congrArg (occurrenceChart S) ((S.occurrenceSubsingleton r).elim _ _)

theorem scheduleNode_notSuccessor {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (h : ¬ ∃ p, p + 1 = r.1) :
    scheduleNode S r = .plain := by
  have hn : ¬ Nonempty (Occurrence L r) := by
    rintro ⟨⟨s,hs,n,hn⟩⟩
    obtain ⟨p,hp⟩ := S.successors s hs n
    exact h ⟨p,hp.trans hn⟩
  exact dite_eq_right hn

theorem scheduleNode_limitZero {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (h : IsSuccLimit r.1) :
    scheduleNode S (scheduleLadder L r h 0).1 = .first (S.words r 0) :=
  scheduleNode_occurrence S (⟨r,h,0,rfl⟩ : Occurrence L (scheduleLadder L r h 0).1)

theorem scheduleNode_limitLater {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (h : IsSuccLimit r.1) (n : ℕ) :
    ∃ hn : (scheduleLadder L r h n).1.1 < (scheduleLadder L r h (n+1)).1.1,
      scheduleNode S (scheduleLadder L r h (n+1)).1 =
        .later n ⟨(scheduleLadder L r h n).1,hn⟩ (S.words r (n+1)) (S.words r n) := by
  have hn' : (L.stages r.1 h n).1 < (L.stages r.1 h (n+1)).1 :=
    L.increasing r.1 h (Nat.lt_succ_self n)
  refine ⟨hn',?_⟩
  exact scheduleNode_occurrence S
    (⟨r,h,n+1,rfl⟩ : Occurrence L (scheduleLadder L r h (n+1)).1)

theorem scheduleNode_canonZero {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (s : Rank a) (hs : IsSuccLimit s.1) (n : ℕ) :
    (scheduleNode S (scheduleLadder L s hs n).1).canon 0 = S.words s n (fun _ => 0) := by
  cases n with
  | zero => rw [scheduleNode_limitZero S s hs]; exact congrArg (S.words s 0) (snoc_zero_word 0)
  | succ n =>
    obtain ⟨h,he⟩ := scheduleNode_limitLater S s hs n
    rw [he]
    exact congrArg (S.words s (n+1)) (snoc_zero_word (n+1))

theorem scheduleNode_previousZero {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) :
    match scheduleNode S r with
    | .plain => True
    | .first _ => True
    | .later _ p _ oldCode => (scheduleNode S p.1).canon 0 = oldCode (fun _ => 0) := by
  classical
  by_cases h : Nonempty (Occurrence L r)
  · obtain ⟨⟨s,hs,n,hn⟩⟩ := h
    rw [scheduleNode_occurrence S (⟨s,hs,n,hn⟩ : Occurrence L r)]
    cases n with
    | zero => trivial
    | succ n =>
      exact scheduleNode_canonZero S s hs n
  · have e : scheduleNode S r = .plain := dite_eq_right h
    rw [e]
    trivial

def scheduleShape {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) : Shape r := by
  classical
  exact if h0 : r.1 = 0 then .base h0
    else if hl : IsSuccLimit r.1 then .limit hl (scheduleLadder L r hl) (S.words r)
    else
      let hex : ∃ p : Ordinal.{u}, p + 1 = r.1 := by
        rcases Ordinal.zero_or_succ_or_isSuccLimit r.1 with h | ⟨p,hp⟩ | h
        · exact (h0 h).elim
        · exact ⟨p,by simpa only [Order.succ_eq_add_one] using hp⟩
        · exact (hl h).elim
      let hp : hex.choose < r.1 :=
        (show hex.choose < hex.choose + 1 from
          by simpa only [Order.succ_eq_add_one] using Order.lt_succ hex.choose).trans_eq hex.choose_spec
      .successor ⟨⟨hex.choose,hp.trans r.2⟩,hp⟩ hex.choose_spec (scheduleNode S r).parent

abbrev printedDiagramSpec {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a) :
    DiagramSpec a := ⟨scheduleShape S⟩

theorem scheduleShape_limit {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (h : IsSuccLimit r.1) :
    scheduleShape S r = .limit h (scheduleLadder L r h) (S.words r) := by
  rw [scheduleShape,dite_eq_right h.ne_zero,dite_eq_left h]

def printedDiagramAddressData {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) : LiteralAddressData (printedDiagramSpec S) where
  node := scheduleNode S
  nodeParent := by
    intro r
    change parentSpec (scheduleShape S r) = _
    classical
    by_cases h0 : r.1 = 0
    · have hns : ¬ ∃ p, p + 1 = r.1 := by
        rintro ⟨p,hp⟩
        have h : p < p + 1 := by simpa only [Order.succ_eq_add_one] using Order.lt_succ p
        exact (not_lt_zero (h.trans_eq (hp.trans h0))).elim
      rw [scheduleShape,dite_eq_left h0,scheduleNode_notSuccessor S r hns]
      rfl
    · by_cases hl : IsSuccLimit r.1
      · have hns : ¬ ∃ p, p + 1 = r.1 := by
          rintro ⟨p,hp⟩
          exact hl.succ_ne p (by simpa only [Order.succ_eq_add_one] using hp)
        rw [scheduleShape_limit S r hl,scheduleNode_notSuccessor S r hns]
        rfl
      · rw [scheduleShape,dite_eq_right h0,dite_eq_right hl]
        rfl
  prevZero := by
    intro r d p code oldCode e
    have h := scheduleNode_previousZero S r
    rw [e] at h
    exact h
  limitZero := by
    intro r hl ladder code e
    change scheduleShape S r = .limit hl ladder code at e
    rw [scheduleShape_limit S r hl] at e
    cases e
    exact scheduleNode_limitZero S r hl
  limitLater := by
    intro r hl ladder code e n
    change scheduleShape S r = .limit hl ladder code at e
    rw [scheduleShape_limit S r hl] at e
    cases e
    exact scheduleNode_limitLater S r hl n

theorem printedDiagramAlign {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) : pathIndexAligned (printedDiagramSpec S) L := by
  intro r hl ladder code e n
  change scheduleShape S r = .limit hl ladder code at e
  rw [scheduleShape_limit S r hl] at e
  cases e
  rfl

/-- The full limiting-source degree on the exact printed raw diagram
tower, using its own prescribed countable ladder sequences. -/
theorem rawFullDegreeLower {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (ha : 0 < a) (hc : Countable (Iio a)) (S : PrintedSchedule L a) :
    ∃ f : (FS L a).carrier → Diagram (printedDiagramSpec S), Measurable f ∧
      ∀ x y, (FS L a).rel x y ↔ Prefix (printedDiagramSpec S) a (f x) (f y) :=
  rawJumpLowerLiteral L ha hc _ (printedDiagramAddressData S) (printedDiagramAlign S)

def shapeDefault {a : Ordinal.{u}} {r : Rank a} (s : Shape r) : s.Entry :=
  match s with
  | .base _ => fun _ => false
  | .successor _ _ _ => fun _ => false
  | .limit _ _ _ => fun _ => 0

def diagramDefault {a : Ordinal.{u}} (D : DiagramSpec a) : Diagram D :=
  fun r _ => shapeDefault (D.shape r)

theorem rawInitialDegreeUpper {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (hc : Countable (Iio a)) (D : DiagramSpec a) (b : Ordinal.{u}) (hb : b ≤ a)
    (hbpos : 0 < b) :
    ∃ f : Diagram D → (FS L b).carrier, Measurable f ∧
      ∀ x y, Prefix D b x y ↔ (FS L b).rel (f x) (f y) := by
  have h := wholePrefixClassUpper L hc D 0 b hb (diagramDefault D)
  rw [Ordinal.sub_zero,IntervalCode,ite_eq_right (ne_of_gt hbpos)] at h
  let g (x : Diagram D) : PrefixClass D 0 (diagramDefault D) :=
    ⟨x,fun r hr => (not_lt_zero hr).elim⟩
  exact h.comp g measurable_id.subtype_mk

theorem printedRawFullDegree {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (ha : 0 < a) (hc : Countable (Iio a)) (S : PrintedSchedule L a) :
    (∃ f : (FS L a).carrier → Diagram (printedDiagramSpec S), Measurable f ∧
      ∀ x y, (FS L a).rel x y ↔ Prefix (printedDiagramSpec S) a (f x) (f y)) ∧
    (∃ f : Diagram (printedDiagramSpec S) → (FS L a).carrier, Measurable f ∧
      ∀ x y, Prefix (printedDiagramSpec S) a x y ↔ (FS L a).rel (f x) (f y)) :=
  ⟨rawFullDegreeLower ha hc S,rawInitialDegreeUpper hc _ a le_rfl ha⟩

/-- First assertion of Theorem 4.2.2: P_b on the whole original
diagram product has exactly degree J_b, for every 0 < b <= a. -/
theorem printedRawInitialDegree {L : LadderSystem.{u}} {a b : Ordinal.{u}}
    (hbpos : 0 < b) (hb : b ≤ a) (hc : Countable (Iio a)) (S : PrintedSchedule L a) :
    (∃ f : (FS L b).carrier → Diagram (printedDiagramSpec S), Measurable f ∧
      ∀ x y, (FS L b).rel x y ↔ Prefix (printedDiagramSpec S) b (f x) (f y)) ∧
    (∃ f : Diagram (printedDiagramSpec S) → (FS L b).carrier, Measurable f ∧
      ∀ x y, Prefix (printedDiagramSpec S) b x y ↔ (FS L b).rel (f x) (f y)) :=
  ⟨rawPrefixLowerOfAddressAtlas L hbpos hb hc _
      (printedDiagramAddressData S).atlas (printedDiagramAlign S),
    rawInitialDegreeUpper hc _ b hb hbpos⟩

theorem vertexEq_dependsOnPrefix {a : Ordinal.{u}} (D : DiagramSpec a)
    (x y x' y' : Diagram D) :
    ∀ r : Rank a, (∀ s : Rank a, s.1 ≤ r.1 → x s = x' s) →
      (∀ s : Rank a, s.1 ≤ r.1 → y s = y' s) →
      ∀ i j, vertexEq D x y r i j ↔ vertexEq D x' y' r i j := by
  have wf : WellFounded (fun r s : Rank a => r.1 < s.1) := InvImage.wf Subtype.val wellFounded_lt
  intro r
  induction r using wf.induction with
  | h r ih =>
    intro hx hy i j
    have he : (fun q : Before r => vertexEq D x y q.1) =
        (fun q : Before r => vertexEq D x' y' q.1) := by
      funext q m n
      exact propext (ih q.1 q.2
        (fun s hs => hx s (hs.trans q.2.le)) (fun s hs => hy s (hs.trans q.2.le)) m n)
    rw [vertexEq_unfold D x y,vertexEq_unfold D x' y',he,hx r le_rfl,hy r le_rfl]

/-- Use one different fixed predecessor value for each bit. The
result compares by the bit real even if the remaining roster repeats. -/
def anchoredRow (pick : ℕ → ℕ) (c : ℕ → Bool) (n : ℕ) : Bool := by
  classical
  exact decide (∃ k, pick k = n ∧ c k = true)

theorem anchoredRow_read (pick : ℕ → ℕ) (c : ℕ → Bool) (n : ℕ) :
    anchoredRow pick c n = true ↔ ∃ k, pick k = n ∧ c k = true := by
  simp [anchoredRow]

theorem anchoredRow_measurable (pick : ℕ → ℕ) :
    Measurable (anchoredRow pick) := by
  classical
  apply measurable_pi_iff.2
  intro n
  have hn : MeasurableSet {c : ℕ → Bool | ∃ k, pick k = n ∧ c k = true} := by
    have h (k) : MeasurableSet {c : ℕ → Bool | pick k = n ∧ c k = true} := by
      by_cases h : pick k = n
      · simp only [h,true_and]
        exact (measurable_pi_apply k) (MeasurableSet.singleton _)
      · simp [h]
    convert MeasurableSet.iUnion h using 1
    ext c
    simp only [mem_ofPred_eq,mem_iUnion]
  have e : (fun c => anchoredRow pick c n) =
      Set.piecewise {c : ℕ → Bool | ∃ k, pick k = n ∧ c k = true} (fun _ => true) (fun _ => false) := by
    funext c
    by_cases h : ∃ k, pick k = n ∧ c k = true <;> simp [anchoredRow,Set.piecewise,h]
  rw [e]
  exact Measurable.piecewise hn measurable_const measurable_const

theorem anchoredRow_compare {R : ℕ → ℕ → Prop} (pick : ℕ → ℕ)
    (h : ∀ i j, R (pick i) (pick j) ↔ i = j) (c d : ℕ → Bool) :
    neighborEq R (anchoredRow pick c) (anchoredRow pick d) ↔ c = d := by
  constructor
  · intro ⟨hxy,hyx⟩
    funext k
    cases hc : c k <;> cases hd : d k
    · rfl
    · have hsel := (anchoredRow_read pick d _).2 ⟨k,rfl,hd⟩
      obtain ⟨n,hn,hr⟩ := hyx (pick k) hsel
      obtain ⟨j,rfl,hj⟩ := (anchoredRow_read pick c _).1 hn
      have e := (h j k).1 hr
      exact ((e ▸ hj).symm.trans hc).symm
    · have hsel := (anchoredRow_read pick c _).2 ⟨k,rfl,hc⟩
      obtain ⟨n,hn,hr⟩ := hxy (pick k) hsel
      obtain ⟨j,rfl,hj⟩ := (anchoredRow_read pick d _).1 hn
      have e := (h k j).1 hr
      have impossible : d k = true := e.symm ▸ hj
      rw [hd] at impossible
      cases impossible
    · rfl
  · rintro rfl
    constructor <;> intro n hn
    · obtain ⟨k,rfl,_⟩ := (anchoredRow_read pick c n).1 hn
      exact ⟨_,hn,(h k k).2 rfl⟩
    · obtain ⟨k,rfl,_⟩ := (anchoredRow_read pick c n).1 hn
      exact ⟨_,hn,(h k k).2 rfl⟩

def anchoredPath (c : ℕ → Bool) (n : ℕ) : ℕ := if c n then 1 else 0

theorem anchoredPath_measurable : Measurable anchoredPath :=
  measurable_pi_iff.2 fun n => (measurable_of_countable (fun q : Bool => if q then 1 else 0)).comp
    (measurable_pi_apply n)

theorem anchoredPath_injective : Injective anchoredPath := by
  intro x y h
  funext n
  have hn := congrFun h n
  cases hx : x n <;> cases hy : y n <;> simp_all [anchoredPath]

/-- The seed at a good fixed limit prefix is a path in the existing
tree, not a newly selected address tree. -/
theorem anchoredPath_compare (prefixCode : ∀ n, (Fin (n+1) → ℕ) ≃ ℕ)
    (R : ℕ → ℕ → ℕ → Prop) (h : ∀ n i j, R n i j ↔ i = j) (c d : ℕ → Bool) :
    (∀ n, R n (prefixRead n (prefixCode n) (anchoredPath c))
      (prefixRead n (prefixCode n) (anchoredPath d))) ↔ c = d := by
  constructor
  · intro hh
    apply anchoredPath_injective
    funext n
    have e := (prefixCode n).injective ((h n _ _).1 (hh n))
    exact congrFun e (Fin.last n)
  · rintro rfl n
    exact (h n _ _).2 rfl

structure CutRungs (L : LadderSystem.{u}) (r γ : Ordinal.{u}) (hl : IsSuccLimit r) where
  skip : ℕ
  before : ∀ n < skip, (L.stages r hl n).1 < γ
  after : ∀ n, γ ≤ (L.stages r hl (skip+n)).1

def cutRungs (L : LadderSystem.{u}) (r γ : Ordinal.{u}) (hl : IsSuccLimit r)
    (hc : Countable (Iio r)) (hr : γ < r) : CutRungs L r γ hl := by
  classical
  let hex : ∃ n, γ ≤ (L.stages r hl n).1 := L.cofinal r hl hc γ hr
  let n := Nat.find hex
  have hn : γ ≤ (L.stages r hl n).1 := Nat.find_spec hex
  refine ⟨n,fun k hk => lt_of_not_ge ?_,fun k => hn.trans ?_⟩
  · intro hp
    exact (Nat.not_le_of_lt hk) (Nat.find_min' hex hp)
  · show (L.stages r hl n).1 ≤ (L.stages r hl (n+k)).1
    exact (L.increasing r hl).monotone (Nat.le_add_right n k)

def tailRung {L : LadderSystem.{u}} {r γ : Ordinal.{u}} {hl : IsSuccLimit r}
    (B : CutRungs L r γ hl) (n : ℕ) : Iio (r - γ) :=
  ⟨(L.stages r hl (B.skip+n)).1 - γ,
    (Ordinal.sub_lt_of_le (B.after n)).2
      ((L.stages r hl (B.skip+n)).2.trans_eq (Ordinal.add_sub_cancel_of_le
        ((B.after n).trans (L.stages r hl (B.skip+n)).2.le)).symm)⟩

theorem tailRung_increasing {L : LadderSystem.{u}} {r γ : Ordinal.{u}} {hl : IsSuccLimit r}
    (B : CutRungs L r γ hl) : StrictMono (tailRung B) := by
  intro i j hij
  change (L.stages r hl (B.skip+i)).1 - γ < (L.stages r hl (B.skip+j)).1 - γ
  have h : (L.stages r hl (B.skip+i)).1 < (L.stages r hl (B.skip+j)).1 :=
    L.increasing r hl (Nat.add_lt_add_left hij B.skip)
  exact (Ordinal.sub_lt_of_le (B.after i)).2 (h.trans_eq (Ordinal.add_sub_cancel_of_le (B.after j)).symm)

theorem tailRung_cofinal {L : LadderSystem.{u}} {r γ : Ordinal.{u}} {hl : IsSuccLimit r}
    (hc : Countable (Iio r)) (_hr : γ < r) (B : CutRungs L r γ hl) :
    ∀ x < r - γ, ∃ n, x ≤ (tailRung B n).1 := by
  intro x hx
  have hu : γ + x < r := (Ordinal.lt_sub).1 hx
  obtain ⟨k,hk⟩ := L.cofinal r hl hc (γ+x) hu
  have hs : B.skip ≤ k := by
    by_contra! hsmall
    exact (B.before k hsmall).not_ge (le_self_add.trans hk)
  let n := k - B.skip
  have e : B.skip + n = k := by
    rw [Nat.add_comm,Nat.sub_add_cancel hs]
  refine ⟨n,(Ordinal.le_sub_of_le (B.after n)).2 ?_⟩
  rwa [e]

theorem limit_tail_of_limit {r γ : Ordinal.{u}} (hl : IsSuccLimit r) (hγ : γ < r) :
    IsSuccLimit (r - γ) := by
  have hs := Ordinal.add_sub_cancel_of_le hγ.le
  rcases Ordinal.zero_or_succ_or_isSuccLimit (r-γ) with h | ⟨p,h⟩ | h
  · rw [h,add_zero] at hs
    exact (hγ.ne hs).elim
  · have e : Order.succ (γ+p) = r := by
      rw [Order.succ_eq_add_one,add_assoc,← Order.succ_eq_add_one,h,hs]
    exact (hl.succ_ne _ e).elim
  · exact h

/-- Reindex a chosen ladder by discarding the finite fixed-prefix part.
Outside the target height, the original ladder choices are retained. -/
def shiftedLadders (L : LadderSystem.{u}) (a γ : Ordinal.{u}) (hc : Countable (Iio a)) :
    LadderSystem.{u} := by
  classical
  let shifted (o : Ordinal.{u}) (ho : IsSuccLimit o) (hb : γ+o<a) : CutRungs L (γ+o) γ
      (Ordinal.isSuccLimit_add γ ho) :=
    cutRungs L (γ+o) γ (Ordinal.isSuccLimit_add γ ho)
      (countableOrdinalDown hc hb.le) (by simpa only [add_zero] using add_lt_add_right ho.pos γ)
  let castRung {o p : Ordinal.{u}} (h : o = p) (t : Iio o) : Iio p :=
    ⟨t.1,h ▸ t.2⟩
  let cut (o : Ordinal.{u}) (ho : IsSuccLimit o) (hb : γ+o<a) (n : ℕ) : Iio o :=
    castRung (Ordinal.add_sub_cancel γ o) (tailRung (shifted o ho hb) n)
  refine
    { stages := fun o ho => if hb : γ+o<a then cut o ho hb else L.stages o ho
      increasing := ?_
      cofinal := ?_ }
  · intro o ho
    by_cases hb : γ+o<a
    · simp only [dite_eq_left hb]
      intro i j h
      exact tailRung_increasing (shifted o ho hb) h
    · simp only [dite_eq_right hb]
      exact L.increasing o ho
  · intro o ho hco x hx
    by_cases hb : γ+o<a
    · simp only [dite_eq_left hb]
      have hγ : γ < γ + o := by
        simpa only [add_zero] using add_lt_add_right ho.pos γ
      have hx' : x < γ + o - γ := by rwa [Ordinal.add_sub_cancel]
      exact tailRung_cofinal (countableOrdinalDown hc hb.le) hγ (shifted o ho hb) x hx'
    · simp only [dite_eq_right hb]
      exact L.cofinal o ho hco x hx

theorem shiftedLadders_value (L : LadderSystem.{u}) (a γ : Ordinal.{u})
    (hc : Countable (Iio a)) (o : Ordinal.{u}) (ho : IsSuccLimit o) (hb : γ+o<a) (n : ℕ) :
    ((shiftedLadders L a γ hc).stages o ho n).1 =
      (L.stages (γ+o) (Ordinal.isSuccLimit_add γ ho)
        ((cutRungs L (γ+o) γ (Ordinal.isSuccLimit_add γ ho)
          (countableOrdinalDown hc hb.le)
          (by simpa only [add_zero] using add_lt_add_right ho.pos γ)).skip+n)).1 - γ := by
  classical
  simp only [shiftedLadders,dite_eq_left hb]
  rfl

def taggedRow (L : LadderSystem.{u}) (b r : Ordinal.{u}) (port : PlacementSymbol → ℕ)
    (s : PlacementSymbol) (i : ℕ) : Bool := by
  classical
  exact decide (i = port (marker (symbolTag L b r s)) ∨
    ∃ n, i = port (ordinary 0 (symbolChildWord L b r s n)))

theorem taggedRow_comparison (L : LadderSystem.{u}) (source p r : Ordinal.{u})
    (e : p + 1 = r) (x y : (FS L source).carrier) (s t : PlacementSymbol)
    (port : PlacementSymbol → ℕ) (V : ℕ → ℕ → Prop)
    (hV : ∀ u v, V (port u) (port v) ↔ SymbolEq L source p x y u v) :
    neighborEq V (taggedRow L source r port s)
      (taggedRow L source r port t) ↔ SymbolEq L source r x y s t := by
  let head (s : PlacementSymbol) := port (marker (symbolTag L source r s))
  let body (s : PlacementSymbol) n := port (ordinary 0 (symbolChildWord L source r s n))
  have H (s : PlacementSymbol) (i : ℕ) :
      taggedRow L source r port s i = true ↔ i = head s ∨ ∃ n, i = body s n := by
    simp only [taggedRow,decide_eq_true_eq]; rfl
  have rankEq (n) : (children L r).rank n = p :=
    (congrArg (fun q => (children L q).rank n) e.symm).trans (childSuccRank L p n)
  have tags (n m) : (children L r).tag n = (children L r).tag m := by
    rw [← e,childSuccTag,childSuccTag]
  have pos : 0 < r := by rw [← e]; exact zero_le.trans_lt (by
    simpa only [Order.succ_eq_add_one] using Order.lt_succ p)
  have hh : V (head s) (head t) ↔ symbolTag L source r s = symbolTag L source r t :=
    (hV _ _).trans markerEq
  have hb (n m) : V (body s n) (body t m) ↔
      SameValue L (child L ⟨r,symbolValue L source r x s⟩ n)
        (child L ⟨r,symbolValue L source r y t⟩ m) := by
    change V (port (ordinary 0 (symbolChildWord L source r s n)))
      (port (ordinary 0 (symbolChildWord L source r t m))) ↔ _
    rw [hV,← symbolChildAt_eq x s n 0 (rankEq n),
      ← symbolChildAt_eq y t m 0 (rankEq m),sameValue_of_sameRank]
    exact ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩
  have noHb (m) : ¬ V (head s) (body t m) :=
    fun h => noMarkerOrdinary ((hV _ _).1 h)
  have noBh (n) : ¬ V (body s n) (head t) :=
    fun h => noOrdinaryMarker ((hV _ _).1 h)
  constructor
  · intro ⟨hxy,hyx⟩
    have htag : symbolTag L source r s = symbolTag L source r t := by
      obtain ⟨j,hj,h⟩ := hxy (head s) ((H s _).2 (Or.inl rfl))
      rcases (H t _).1 hj with rfl | ⟨m,rfl⟩
      · exact hh.1 h
      · exact (noHb _ h).elim
    refine ⟨htag, (children L r).reflect pos _ _ ?_ ?_⟩
    · intro n
      obtain ⟨j,hj,h⟩ := hxy (body s n) ((H s _).2 (Or.inr ⟨n,rfl⟩))
      rcases (H t _).1 hj with rfl | ⟨m,rfl⟩
      · exact (noBh _ h).elim
      · exact ⟨m,tags n m,(hb n m).1 h⟩
    · intro m
      obtain ⟨i,hi,h⟩ := hyx (body t m) ((H t _).2 (Or.inr ⟨m,rfl⟩))
      rcases (H s _).1 hi with rfl | ⟨n,rfl⟩
      · exact (noHb _ h).elim
      · exact ⟨n,tags n m,(hb n m).1 h⟩
  · intro hs
    constructor
    · intro i hi
      rcases (H s _).1 hi with rfl | ⟨n,rfl⟩
      · exact ⟨head t,(H t _).2 (Or.inl rfl),hh.2 hs.1⟩
      · obtain ⟨m,_,hm⟩ := (children L r).forth _ _ hs.2 n
        exact ⟨body t m,(H t _).2 (Or.inr ⟨m,rfl⟩),(hb n m).2 hm⟩
    · intro j hj
      rcases (H t _).1 hj with rfl | ⟨m,rfl⟩
      · exact ⟨head s,(H s _).2 (Or.inl rfl),hh.2 hs.1⟩
      · obtain ⟨n,_,hn⟩ := (children L r).forth _ _ ((FS L r).equiv.symm hs.2) m
        exact ⟨body s n,(H s _).2 (Or.inr ⟨n,rfl⟩),(hb n m).2 (sameValue_symm hn)⟩


def GoodSeed {a : Ordinal.{u}} (D : DiagramSpec a) (x₀ : Diagram D) {r : Rank a} :
    Shape r → Prop
  | .base _ => True
  | .successor p _ _ => ∃ pick : ℕ → ℕ,
      ∀ i j, vertexEq D x₀ x₀ p.1 (pick i) (pick j) ↔ i = j
  | .limit _ ladder _ => ∀ n i j, vertexEq D x₀ x₀ (ladder n).1 i j ↔ i = j

def seedEntry {a : Ordinal.{u}} (D : DiagramSpec a) (x₀ : Diagram D) {r : Rank a}
    (s : Shape r) (h : GoodSeed D x₀ s) : (ℕ → Bool) → s.Entry := by
  cases s with
  | base _ => exact id
  | successor p e pa => exact anchoredRow h.choose
  | limit hl ladder code => exact anchoredPath

theorem seedEntry_measurable {a : Ordinal.{u}} (D : DiagramSpec a) (x₀ : Diagram D) {r : Rank a}
    (s : Shape r) (h : GoodSeed D x₀ s) : Measurable (seedEntry D x₀ s h) := by
  cases s with
  | base => exact measurable_id
  | successor => exact anchoredRow_measurable h.choose
  | limit => exact anchoredPath_measurable

theorem seedEntry_compare {a : Ordinal.{u}} (D : DiagramSpec a) (x₀ : Diagram D) {r : Rank a}
    (s : Shape r) (h : GoodSeed D x₀ s) (c d : ℕ → Bool) (i j : ℕ) :
    shapeEq s (fun q => vertexEq D x₀ x₀ q.1) (seedEntry D x₀ s h c) (seedEntry D x₀ s h d) i j ↔
      c = d ∧ parentEq (fun q => vertexEq D x₀ x₀ q.1) (parentSpec s) i j := by
  cases s with
  | base => exact ⟨fun h => ⟨h,trivial⟩, And.left⟩
  | successor p e pa =>
    exact and_congr (anchoredRow_compare h.choose h.choose_spec c d) Iff.rfl
  | limit hl ladder code =>
    have hp := anchoredPath_compare code (fun n => vertexEq D x₀ x₀ (ladder n).1) h c d
    exact ⟨fun h => ⟨hp.1 h,trivial⟩,fun h => hp.2 h.1⟩

structure LateRungs {a : Ordinal.{u}} (L : LadderSystem.{u}) (γ : Ordinal.{u})
    (r : Rank a) (ladder : ℕ → Before r) where
  skip : ℕ
  before : ∀ n < skip, (ladder n).1.1 < γ
  after : ∀ n, γ ≤ (ladder (skip+n)).1.1
  align : ∀ n, (children L (r.1-γ)).rank n = (ladder (skip+n)).1.1 - γ

structure TailLayout {a : Ordinal.{u}} (L : LadderSystem.{u}) (D : DiagramSpec a)
    (γ : Ordinal.{u}) where
  rungs : ∀ r : Rank a, γ < r.1 → ∀ hl ladder code, D.shape r = .limit hl ladder code →
    LateRungs L γ r ladder

theorem shifted_child_rank (L : LadderSystem.{u}) (a γ : Ordinal.{u})
    (hc : Countable (Iio a)) (r : Rank a) (hl : IsSuccLimit r.1) (hγ : γ < r.1) (n : ℕ) :
    (children (shiftedLadders L a γ hc) (r.1-γ)).rank n =
      (L.stages r.1 hl
        ((cutRungs L r.1 γ hl (countableOrdinalDown hc (show r.1 ≤ a from le_of_lt r.2)) hγ).skip+n)).1 - γ := by
  let o := r.1 - γ
  have ho := limit_tail_of_limit hl hγ
  have e : γ+o = r.1 := Ordinal.add_sub_cancel_of_le hγ.le
  have hb : γ+o < a := e ▸ r.2
  rw [childLimitRank _ _ ho]
  have he := shiftedLadders_value L a γ hc o ho hb n
  rw [he]
  have transport (t : Ordinal.{u}) (ht : IsSuccLimit t) (ct : Countable (Iio t))
      (hgt : γ < t) (et : t = r.1) :
      (L.stages t ht ((cutRungs L t γ ht ct hgt).skip+n)).1 - γ =
        (L.stages r.1 hl ((cutRungs L r.1 γ hl (countableOrdinalDown hc (le_of_lt r.2)) hγ).skip+n)).1 - γ := by
    subst t
    rfl
  exact transport _ _ _ _ e

def printedTailLayout {a γ : Ordinal.{u}} (L : LadderSystem.{u}) (hc : Countable (Iio a))
    (S : PrintedSchedule L a) : TailLayout (shiftedLadders L a γ hc) (printedDiagramSpec S) γ where
  rungs := by
    intro r hγ hl ladder code e
    change scheduleShape S r = .limit hl ladder code at e
    rw [scheduleShape_limit S r hl] at e
    cases e
    let B := cutRungs L r.1 γ hl (countableOrdinalDown hc r.2.le) hγ
    exact ⟨B.skip,B.before,B.after,shifted_child_rank L a γ hc r hl hγ⟩

def latePath {a : Ordinal.{u}} (L : LadderSystem.{u}) (source γ : Ordinal.{u})
    {r : Rank a} {ladder : ℕ → Before r} (B : LateRungs L γ r ladder)
    (s : PlacementSymbol) (n : ℕ) : ℕ :=
  if n < B.skip then 0 else
    symbolEquiv (ordinary
      (if n = B.skip then symbolTag L source (r.1-γ) s else 0)
      (symbolChildWord L source (r.1-γ) s (n - B.skip)))

def lateAtShape {a : Ordinal.{u}} (L : LadderSystem.{u}) (source γ : Ordinal.{u})
    (D : DiagramSpec a) (At : AddressAtlas D) (F : TailLayout L D γ)
    (r : Rank a) (h : γ < r.1) (shape : Shape r) (E : D.shape r = shape) (s : PlacementSymbol) :
    shape.Entry := by
  cases shape with
  | base h0 => exact fun _ => false
  | successor p e pa =>
    exact taggedRow L source (r.1-γ) (fun s => At.canon p.1 (symbolEquiv s)) s
  | limit hl ladder code =>
    exact latePath L source γ (F.rungs r h hl ladder code E) s

def lateEntry {a : Ordinal.{u}} (L : LadderSystem.{u}) (source γ : Ordinal.{u})
    (D : DiagramSpec a) (At : AddressAtlas D) (F : TailLayout L D γ)
    (r : Rank a) (h : γ < r.1) (s : PlacementSymbol) : (D.shape r).Entry :=
  lateAtShape L source γ D At F r h (D.shape r) rfl s

def goodAnchoring {a : Ordinal.{u}} (D : DiagramSpec a) (γ : Ordinal.{u}) (x₀ : Diagram D) : Prop :=
  ∀ r : Rank a, r.1 = γ → GoodSeed D x₀ (D.shape r)

def anchoredEntry {a source γ : Ordinal.{u}} (L : LadderSystem.{u})
    (D : DiagramSpec a) (At : AddressAtlas D) (F : TailLayout L D γ)
    (x₀ : Diagram D) (G : goodAnchoring D γ x₀) (r : Rank a) (i : ℕ) (x : (FS L source).carrier) :
    (D.shape r).Entry := by
  classical
  let s := symbolEquiv.symm (At.slot r i)
  exact if h : r.1 < γ then x₀ r i
    else if eq : r.1 = γ then seedEntry D x₀ (D.shape r) (G r eq)
      (cantorTag (symbolTag L source (r.1-γ) s)
        (transportCode ((congrArg (FS L) (by rw [eq,Ordinal.sub_self])).trans (fs_zero L))
          (symbolValue L source (r.1-γ) x s)))
    else lateEntry L source γ D At F r (lt_of_le_of_ne (le_of_not_gt h) (Ne.symm eq)) s

def anchoredDiagrams {a source γ : Ordinal.{u}} (L : LadderSystem.{u})
    (D : DiagramSpec a) (At : AddressAtlas D) (F : TailLayout L D γ)
    (x₀ : Diagram D) (G : goodAnchoring D γ x₀) (x : (FS L source).carrier) : Diagram D :=
  fun r i => anchoredEntry L D At F x₀ G r i x

theorem anchoredEntry_measurable {a source γ : Ordinal.{u}} (L : LadderSystem.{u})
    (D : DiagramSpec a) (At : AddressAtlas D) (F : TailLayout L D γ)
    (x₀ : Diagram D) (G : goodAnchoring D γ x₀) (r : Rank a) (i : ℕ) :
    Measurable (anchoredEntry (source := source) L D At F x₀ G r i) := by
  classical
  by_cases h : r.1 < γ
  · have e : anchoredEntry (source := source) L D At F x₀ G r i = fun _ => x₀ r i := by
      funext x
      exact dite_eq_left h
    rw [e]
    exact measurable_const
  · by_cases eq : r.1 = γ
    · let s := symbolEquiv.symm (At.slot r i)
      have he : (FS L (r.1-γ)) = Cantor :=
        (congrArg (FS L) (by rw [eq,Ordinal.sub_self])).trans (fs_zero L)
      have e : anchoredEntry (source := source) L D At F x₀ G r i = fun x =>
          seedEntry D x₀ (D.shape r) (G r eq)
            (cantorTag (symbolTag L source (r.1-γ) s) (transportCode he (symbolValue L source (r.1-γ) x s))) := by
        funext x
        unfold anchoredEntry
        rw [dite_eq_right h,dite_eq_left eq]
      rw [e]
      exact (seedEntry_measurable D x₀ (D.shape r) (G r eq)).comp
        ((cantorTags.measurable (symbolTag L source (r.1-γ) s)).comp
          ((transportCode_measurable he).comp (symbolValue_measurable L source (r.1-γ) s)))
    · have e : anchoredEntry (source := source) L D At F x₀ G r i =
          fun _ => lateEntry L source γ D At F r (lt_of_le_of_ne (le_of_not_gt h) (Ne.symm eq))
            (symbolEquiv.symm (At.slot r i)) := by
        funext x
        unfold anchoredEntry
        rw [dite_eq_right h,dite_eq_right eq]
      rw [e]
      exact measurable_const

theorem anchoredDiagrams_measurable {a source γ : Ordinal.{u}} (L : LadderSystem.{u})
    (D : DiagramSpec a) (At : AddressAtlas D) (F : TailLayout L D γ)
    (x₀ : Diagram D) (G : goodAnchoring D γ x₀) :
    Measurable (anchoredDiagrams (source := source) L D At F x₀ G) :=
  measurable_pi_iff.2 fun r => measurable_pi_iff.2 fun i =>
    anchoredEntry_measurable (source := source) L D At F x₀ G r i

theorem anchoredDiagrams_extends {a source γ : Ordinal.{u}} (L : LadderSystem.{u})
    (D : DiagramSpec a) (At : AddressAtlas D) (F : TailLayout L D γ)
    (x₀ : Diagram D) (G : goodAnchoring D γ x₀) (x : (FS L source).carrier)
    (r : Rank a) (h : r.1 < γ) : anchoredDiagrams L D At F x₀ G x r = x₀ r := by
  funext i
  exact dite_eq_left h

theorem anchoredVertex_old {a source γ : Ordinal.{u}} (L : LadderSystem.{u})
    (D : DiagramSpec a) (At : AddressAtlas D) (F : TailLayout L D γ)
    (x₀ : Diagram D) (G : goodAnchoring D γ x₀) (x y : (FS L source).carrier)
    (r : Rank a) (h : r.1 < γ) (i j : ℕ) :
    vertexEq D (anchoredDiagrams L D At F x₀ G x) (anchoredDiagrams L D At F x₀ G y) r i j ↔
      vertexEq D x₀ x₀ r i j :=
  vertexEq_dependsOnPrefix D _ _ x₀ x₀ r
    (fun s hs => anchoredDiagrams_extends L D At F x₀ G x s (hs.trans_lt h))
    (fun s hs => anchoredDiagrams_extends L D At F x₀ G y s (hs.trans_lt h)) i j

theorem latePath_firstFree {a : Ordinal.{u}} (L : LadderSystem.{u}) (source γ : Ordinal.{u})
    {r : Rank a} {ladder : ℕ → Before r} (B : LateRungs L γ r ladder)
    (s : PlacementSymbol) (n : ℕ) :
    latePath L source γ B s (B.skip+n) =
      symbolEquiv (ordinary (if n = 0 then symbolTag L source (r.1-γ) s else 0)
        (symbolChildWord L source (r.1-γ) s n)) := by
  simp only [latePath, ite_eq_right (not_lt.mpr (Nat.le_add_right _ _)),
    Nat.add_sub_cancel_left, Nat.add_eq_left]

theorem lateLimitComparison {a source γ : Ordinal.{u}} (L : LadderSystem.{u})
    (D : DiagramSpec a) (At : AddressAtlas D) (hc : Countable (Iio a))
    {r : Rank a} (hγ : γ < r.1) (hl : IsSuccLimit r.1) (ladder : ℕ → Before r)
    (code : ∀ n, (Fin (n+1) → ℕ) ≃ ℕ) (e : D.shape r = .limit hl ladder code)
    (B : LateRungs L γ r ladder) (x y : (FS L source).carrier) (s t : PlacementSymbol)
    (U V x₀ : Diagram D)
    (hOld : ∀ q : Rank a, q.1 < γ → ∀ i j, vertexEq D U V q i j ↔ vertexEq D x₀ x₀ q i j)
    (hV : ∀ n, γ ≤ (ladder n).1.1 → ∀ i j,
      vertexEq D U V (ladder n).1 i j ↔
        SymbolEq L source ((ladder n).1.1-γ) x y
          (symbolEquiv.symm (At.slot (ladder n).1 i)) (symbolEquiv.symm (At.slot (ladder n).1 j)) ∧
        ParentAgreement D U V (ladder n).1 i j) :
    (∀ n, vertexEq D U V (ladder n).1
      (prefixRead n (code n) (latePath L source γ B s))
      (prefixRead n (code n) (latePath L source γ B t))) ↔
      SymbolEq L source (r.1-γ) x y s t := by
  let u := latePath L source γ B s
  let v := latePath L source γ B t
  let label (q : PlacementSymbol) (n : ℕ) := if n = 0 then symbolTag L source (r.1-γ) q else 0
  let i (n : ℕ) := prefixRead n (code n) u
  let j (n : ℕ) := prefixRead n (code n) v
  change (∀ n, vertexEq D U V (ladder n).1 (i n) (j n)) ↔ _
  have hearly (n : ℕ) (hn : n < B.skip) :
      vertexEq D U V (ladder n).1 (i n) (j n) := by
    have he : i n = j n := by
      unfold i j prefixRead
      congr 1
      funext k
      have hk : k.1 < B.skip := (Nat.le_of_lt_succ k.2).trans_lt hn
      simp only [u,v,latePath,ite_eq_left hk]
    rw [he]
    apply (hOld _ (B.before n hn) _ _).2
    have hr := (readsFullVertex L hc D (ladder n).1).equivalence.refl (x₀,j n)
    exact hr
  have childCode (n) :
      SymbolEq L source ((ladder (B.skip+n)).1.1-γ) x y
        (symbolEquiv.symm (At.slot (ladder (B.skip+n)).1 (i (B.skip+n))))
        (symbolEquiv.symm (At.slot (ladder (B.skip+n)).1 (j (B.skip+n)))) ↔
      label s n = label t n ∧ SameValue L (child L ⟨r.1-γ,symbolValue L source (r.1-γ) x s⟩ n)
        (child L ⟨r.1-γ,symbolValue L source (r.1-γ) y t⟩ n) := by
    unfold i j
    rw [At.pathSlot r hl ladder code e u,At.pathSlot r hl ladder code e v]
    simp only [u,v,latePath_firstFree,Equiv.symm_apply_apply,ordinaryEq]
    rw [← symbolChildAt_eq x s n (label s n) (B.align n),
      ← symbolChildAt_eq y t n (label t n) (B.align n),sameValue_of_sameRank]
    rfl
  have hlim := limit_tail_of_limit hl hγ
  constructor
  · intro h
    have hh (n) := (childCode n).1 ((hV _ (B.after n) _ _).1 (h (B.skip+n))).1
    have htag : symbolTag L source (r.1-γ) s = symbolTag L source (r.1-γ) t := by
      simpa only [label,ite_eq_left rfl] using (hh 0).1
    refine ⟨htag,(children L (r.1-γ)).reflect hlim.pos _ _ ?_ ?_⟩
    · exact fun n => ⟨n,rfl,(hh n).2⟩
    · exact fun n => ⟨n,rfl,(hh n).2⟩
  · intro hs
    have hh (n) : SameValue L (child L ⟨r.1-γ,symbolValue L source (r.1-γ) x s⟩ n)
        (child L ⟨r.1-γ,symbolValue L source (r.1-γ) y t⟩ n) := by
      obtain ⟨m,hm,hrel⟩ := (children L (r.1-γ)).forth _ _ hs.2 n
      rw [childLimitTag L _ hlim,childLimitTag L _ hlim] at hm
      subst m
      exact hrel
    have sym (n) := (childCode n).2 ⟨by simp [label,hs.1],hh n⟩
    have hlate (n : ℕ) : vertexEq D U V (ladder (B.skip+n)).1 (i (B.skip+n)) (j (B.skip+n)) := by
      induction n with
      | zero =>
        refine (hV _ (B.after 0) _ _).2 ⟨sym 0,?_⟩
        rw [Nat.add_zero]
        cases E : B.skip with
        | zero =>
          change ParentAgreement D U V (ladder 0).1
            (prefixRead 0 (code 0) u) (prefixRead 0 (code 0) v)
          unfold ParentAgreement
          rw [At.pathParentZero r hl ladder code e u,At.pathParentZero r hl ladder code e v]
          trivial
        | succ k =>
          change ParentAgreement D U V (ladder (k+1)).1
            (prefixRead (k+1) (code (k+1)) u) (prefixRead (k+1) (code (k+1)) v)
          unfold ParentAgreement
          rw [At.pathParentSucc r hl ladder code e u k,At.pathParentSucc r hl ladder code e v k]
          exact ⟨rfl,hearly k (E.symm ▸ Nat.lt_succ_self k)⟩
      | succ n ih =>
        refine (hV _ (B.after (n+1)) _ _).2 ⟨sym (n+1),?_⟩
        change ParentAgreement D U V (ladder (B.skip+n+1)).1
          (prefixRead (B.skip+n+1) (code (B.skip+n+1)) u)
          (prefixRead (B.skip+n+1) (code (B.skip+n+1)) v)
        unfold ParentAgreement
        rw [At.pathParentSucc r hl ladder code e u (B.skip+n),
          At.pathParentSucc r hl ladder code e v (B.skip+n)]
        exact ⟨rfl,ih⟩
    intro n
    rcases lt_or_ge n B.skip with hl | hg
    · exact hearly n hl
    · have he : B.skip + (n-B.skip) = n := by rw [Nat.add_comm,Nat.sub_add_cancel hg]
      exact he ▸ hlate (n-B.skip)

theorem anchoredEntry_seed {a source γ : Ordinal.{u}} (L : LadderSystem.{u})
    (D : DiagramSpec a) (At : AddressAtlas D) (F : TailLayout L D γ)
    (x₀ : Diagram D) (G : goodAnchoring D γ x₀) (r : Rank a) (i : ℕ)
    (eq : r.1 = γ) (x : (FS L source).carrier) :
    anchoredEntry L D At F x₀ G r i x =
      seedEntry D x₀ (D.shape r) (G r eq)
        (cantorTag (symbolTag L source (r.1-γ) (symbolEquiv.symm (At.slot r i)))
          (transportCode ((congrArg (FS L) (by rw [eq,Ordinal.sub_self])).trans (fs_zero L))
            (symbolValue L source (r.1-γ) x (symbolEquiv.symm (At.slot r i))))) := by
  have h : ¬ r.1 < γ := by rw [eq]; exact lt_irrefl _
  unfold anchoredEntry
  rw [dite_eq_right h,dite_eq_left eq]

theorem anchoredEntry_late {a source γ : Ordinal.{u}} (L : LadderSystem.{u})
    (D : DiagramSpec a) (At : AddressAtlas D) (F : TailLayout L D γ)
    (x₀ : Diagram D) (G : goodAnchoring D γ x₀) (r : Rank a) (i : ℕ)
    (h : γ < r.1) (x : (FS L source).carrier) :
    anchoredEntry L D At F x₀ G r i x =
      lateAtShape L source γ D At F r h (D.shape r) rfl (symbolEquiv.symm (At.slot r i)) := by
  unfold anchoredEntry
  rw [dite_eq_right h.not_gt,dite_eq_right h.ne']
  rfl

theorem anchoredSeedVertex {a source γ : Ordinal.{u}} (L : LadderSystem.{u})
    (D : DiagramSpec a) (At : AddressAtlas D) (F : TailLayout L D γ)
    (x₀ : Diagram D) (G : goodAnchoring D γ x₀) (r : Rank a) (eq : r.1 = γ)
    (x y : (FS L source).carrier) (i j : ℕ) :
    vertexEq D (anchoredDiagrams L D At F x₀ G x) (anchoredDiagrams L D At F x₀ G y) r i j ↔
      SymbolEq L source (r.1-γ) x y
        (symbolEquiv.symm (At.slot r i)) (symbolEquiv.symm (At.slot r j)) ∧
      ParentAgreement D (anchoredDiagrams L D At F x₀ G x) (anchoredDiagrams L D At F x₀ G y) r i j := by
  let U := anchoredDiagrams L D At F x₀ G x
  let V := anchoredDiagrams L D At F x₀ G y
  let s := symbolEquiv.symm (At.slot r i)
  let t := symbolEquiv.symm (At.slot r j)
  have H : (fun q : Before r => vertexEq D U V q.1) =
      (fun q : Before r => vertexEq D x₀ x₀ q.1) := by
    funext q m n
    exact propext (anchoredVertex_old L D At F x₀ G x y q.1 (q.2.trans_eq eq) m n)
  change vertexEq D U V r i j ↔ SymbolEq L source (r.1-γ) x y s t ∧ ParentAgreement D U V r i j
  rw [vertexEq_unfold, parentAgreement_eq, H]
  change shapeEq (D.shape r) (fun q => vertexEq D x₀ x₀ q.1)
    (anchoredEntry L D At F x₀ G r i x) (anchoredEntry L D At F x₀ G r j y) i j ↔ _
  rw [anchoredEntry_seed L D At F x₀ G r i eq x,
    anchoredEntry_seed L D At F x₀ G r j eq y,seedEntry_compare]
  let ec : FS L (r.1-γ) = Cantor :=
    (congrArg (FS L) (by rw [eq,Ordinal.sub_self])).trans (fs_zero L)
  have hs : cantorTag (symbolTag L source (r.1-γ) s)
      (transportCode ec (symbolValue L source (r.1-γ) x s)) =
      cantorTag (symbolTag L source (r.1-γ) t)
      (transportCode ec (symbolValue L source (r.1-γ) y t)) ↔
      SymbolEq L source (r.1-γ) x y s t :=
    (cantorTags.compare _ _ _ _).trans (and_congr_right fun _ => transportCode_eq ec _ _)
  exact and_congr hs Iff.rfl

theorem anchoredVertexNormalForm {a source γ : Ordinal.{u}} (L : LadderSystem.{u})
    (D : DiagramSpec a) (At : AddressAtlas D) (F : TailLayout L D γ) (hc : Countable (Iio a))
    (x₀ : Diagram D) (G : goodAnchoring D γ x₀) (x y : (FS L source).carrier) :
    ∀ r : Rank a, γ ≤ r.1 →
      (∀ i j, vertexEq D (anchoredDiagrams L D At F x₀ G x) (anchoredDiagrams L D At F x₀ G y) r i j ↔
        SymbolEq L source (r.1-γ) x y (symbolEquiv.symm (At.slot r i)) (symbolEquiv.symm (At.slot r j)) ∧
        ParentAgreement D (anchoredDiagrams L D At F x₀ G x) (anchoredDiagrams L D At F x₀ G y) r i j) ∧
      (∀ s t, vertexEq D (anchoredDiagrams L D At F x₀ G x) (anchoredDiagrams L D At F x₀ G y) r
        (At.canon r (symbolEquiv s)) (At.canon r (symbolEquiv t)) ↔
        SymbolEq L source (r.1-γ) x y s t) := by
  have wf : WellFounded (fun r s : Rank a => r.1 < s.1) := InvImage.wf Subtype.val wellFounded_lt
  intro r
  induction r using wf.induction with
  | h r ih =>
    intro hr
    let U := anchoredDiagrams L D At F x₀ G x
    let V := anchoredDiagrams L D At F x₀ G y
    have H (i j) : vertexEq D U V r i j ↔
        SymbolEq L source (r.1-γ) x y (symbolEquiv.symm (At.slot r i)) (symbolEquiv.symm (At.slot r j)) ∧
        ParentAgreement D U V r i j := by
      rcases hr.eq_or_lt with e | hl
      · exact anchoredSeedVertex L D At F x₀ G r e.symm x y i j
      · let s := symbolEquiv.symm (At.slot r i)
        let t := symbolEquiv.symm (At.slot r j)
        rw [vertexEq_unfold, parentAgreement_eq]
        change shapeEq (D.shape r) (fun q => vertexEq D U V q.1)
          (anchoredEntry L D At F x₀ G r i x) (anchoredEntry L D At F x₀ G r j y) i j ↔
          SymbolEq L source (r.1-γ) x y s t ∧
            parentEq (fun q => vertexEq D U V q.1) (parentSpec (D.shape r)) i j
        rw [anchoredEntry_late L D At F x₀ G r i hl x,anchoredEntry_late L D At F x₀ G r j hl y]
        have aux (sh : Shape r) (e : D.shape r = sh) :
            shapeEq sh (fun q => vertexEq D U V q.1)
              (lateAtShape L source γ D At F r hl sh e s)
              (lateAtShape L source γ D At F r hl sh e t) i j ↔
              SymbolEq L source (r.1-γ) x y s t ∧
                parentEq (fun q => vertexEq D U V q.1) (parentSpec sh) i j := by
          cases sh with
          | base hzero =>
            exact (not_lt_zero (hl.trans_eq hzero)).elim
          | successor p hp parent =>
            have hγp : γ ≤ p.1.1 := Order.lt_succ_iff.1 (by rwa [Order.succ_eq_add_one,hp])
            have er : p.1.1 - γ + 1 = r.1 - γ := (Ordinal.sub_eq_of_add_eq
              (by rw [← add_assoc,Ordinal.add_sub_cancel_of_le hγp,hp])).symm
            exact and_congr (taggedRow_comparison L source (p.1.1-γ) (r.1-γ) er x y s t
              (fun s => At.canon p.1 (symbolEquiv s)) (vertexEq D U V p.1)
              (ih p.1 p.2 hγp).2) Iff.rfl
          | limit hh ladder code =>
            rw [and_iff_left (show parentEq (fun q => vertexEq D U V q.1)
              (parentSpec (.limit hh ladder code)) i j from trivial)]
            exact lateLimitComparison L D At hc hl hh ladder code e (F.rungs r hl hh ladder code e)
              x y s t U V x₀ (anchoredVertex_old L D At F x₀ G x y)
              (fun n hn => (ih (ladder n).1 (ladder n).2 hn).1)
        exact aux (D.shape r) rfl
    refine ⟨H,fun s t => ?_⟩
    rw [H,At.readCanon,At.readCanon,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    have hp : ParentAgreement D U V r (At.canon r (symbolEquiv s)) (At.canon r (symbolEquiv t)) :=
      canonical_parent_agreement D At U V r _ _ (fun p => by
        rcases lt_or_ge p.1.1 γ with hlt | hge
        · apply (anchoredVertex_old L D At F x₀ G x y p.1 hlt _ _).2
          have he := (readsFullVertex L hc D p.1).equivalence.refl (x₀,At.canon p.1 0)
          exact he
        · rw [← symbolEquiv_marker_zero]
          exact (ih p.1 p.2 hge).2 (marker 0) (marker 0) |>.2
            ⟨rfl,(FS L (p.1.1-γ)).equiv.refl _⟩)
    exact and_iff_left hp

theorem anchoredRosterForth {a source γ θ : Ordinal.{u}} (L : LadderSystem.{u})
    (D : DiagramSpec a) (At : AddressAtlas D) (F : TailLayout L D γ) (hc : Countable (Iio a))
    (x₀ : Diagram D) (G : goodAnchoring D γ x₀) (hs : θ-γ ≤ source)
    {x y : (FS L source).carrier} (hB : BankPrefix L source (θ-γ) x y) :
    ∀ r : Rank a, r.1 < θ → ∀ i, ∃ j,
      vertexEq D (anchoredDiagrams L D At F x₀ G x) (anchoredDiagrams L D At F x₀ G y) r i j := by
  let U := anchoredDiagrams L D At F x₀ G x
  let V := anchoredDiagrams L D At F x₀ G y
  have wf : WellFounded (fun r s : Rank a => r.1 < s.1) := InvImage.wf Subtype.val wellFounded_lt
  intro r
  induction r using wf.induction with
  | h r ih =>
    intro hr i
    rcases lt_or_ge r.1 γ with hlt | hge
    · refine ⟨i,(anchoredVertex_old L D At F x₀ G x y r hlt i i).2 ?_⟩
      have h' := (readsFullVertex L hc D r).equivalence.refl (x₀,i)
      exact h'
    · have hn := (anchoredVertexNormalForm L D At F hc x₀ G x y r hge).1
      have htail : r.1-γ < θ-γ :=
        (Ordinal.sub_lt_of_le hge).2 (hr.trans_eq (Ordinal.add_sub_cancel_of_le
          (hge.trans hr.le)).symm)
      obtain ⟨t,ht⟩ := (symbolRoster_eq_bankRoster.2 (hB ⟨r.1-γ,htail.trans_le hs⟩ htail)).1
        (symbolEquiv.symm (At.slot r i))
      cases E : parentSpec (D.shape r) with
      | none =>
        refine ⟨At.canon r (symbolEquiv t), (hn _ _).2 ⟨?_,?_⟩⟩
        · rw [At.readCanon,Equiv.symm_apply_apply]
          exact ht
        · unfold ParentAgreement
          rw [At.canonicalParent,E]
          unfold parentRef
          rw [E]
          trivial
      | some p =>
        obtain ⟨j₀,hj₀⟩ := ih p.rank.1 p.rank.2 (p.rank.2.trans hr) (p.parent i)
        obtain ⟨j,hj,hp⟩ := At.under r p E j₀ (symbolEquiv t)
        refine ⟨j,(hn _ _).2 ⟨?_,?_⟩⟩
        · rw [hj,Equiv.symm_apply_apply]
          exact ht
        · unfold ParentAgreement
          rw [hp]
          unfold parentRef
          rw [E]
          exact ⟨rfl,hj₀⟩

theorem anchoredPreservesCut {a source γ θ : Ordinal.{u}} (L : LadderSystem.{u})
    (D : DiagramSpec a) (At : AddressAtlas D) (F : TailLayout L D γ) (hc : Countable (Iio a))
    (x₀ : Diagram D) (G : goodAnchoring D γ x₀) (_hg : γ ≤ θ) (hθ : θ ≤ a)
    (hs : θ-γ ≤ source) (x y : (FS L source).carrier) :
    BankPrefix L source (θ-γ) x y ↔
      Prefix D θ (anchoredDiagrams L D At F x₀ G x) (anchoredDiagrams L D At F x₀ G y) := by
  constructor
  · intro h r hr
    refine ⟨anchoredRosterForth L D At F hc x₀ G hs h r hr,fun j => ?_⟩
    obtain ⟨i,hi⟩ := anchoredRosterForth L D At F hc x₀ G hs
      ((bankPrefixEquiv L source _).symm h) r hr j
    have h' : VertexComparison D id r (anchoredDiagrams L D At F x₀ G y,j)
        (anchoredDiagrams L D At F x₀ G x,i) := hi
    exact ⟨i,(readsFullVertex L hc D r).equivalence.symm h'⟩
  · intro h d hd
    have he : γ+d.1 < θ := (Ordinal.lt_sub).1 hd
    let r : Rank a := ⟨γ+d.1,he.trans_le hθ⟩
    have hr : γ ≤ r.1 := le_self_add
    have hn := (anchoredVertexNormalForm L D At F hc x₀ G x y r hr).1
    have hh := h r he
    have h' : BankRosterEq L source (r.1-γ) x y := by
      apply symbolRoster_eq_bankRoster.1
      constructor
      · intro s
        obtain ⟨j,hj⟩ := hh.1 (At.canon r (symbolEquiv s))
        have ht := ((hn _ _).1 hj).1
        rw [At.readCanon,Equiv.symm_apply_apply] at ht
        exact ⟨_,ht⟩
      · intro t
        obtain ⟨i,hi⟩ := hh.2 (At.canon r (symbolEquiv t))
        have ht := ((hn _ _).1 hi).1
        rw [At.readCanon,Equiv.symm_apply_apply] at ht
        exact ⟨_,ht⟩
    simpa only [r,Ordinal.add_sub_cancel] using h'

theorem anchoredDiagrams_prefix {a source γ : Ordinal.{u}} (L : LadderSystem.{u})
    (D : DiagramSpec a) (At : AddressAtlas D) (F : TailLayout L D γ) (hc : Countable (Iio a))
    (x₀ : Diagram D) (G : goodAnchoring D γ x₀) (x : (FS L source).carrier) :
    Prefix D γ (anchoredDiagrams L D At F x₀ G x) x₀ := by
  intro r hr
  have ee (i j) := vertexEq_dependsOnPrefix D (anchoredDiagrams L D At F x₀ G x) x₀ x₀ x₀ r
    (fun s hs => anchoredDiagrams_extends L D At F x₀ G x s (hs.trans_lt hr)) (fun _ _ => rfl) i j
  have h (i) : vertexEq D x₀ x₀ r i i :=
    (readsFullVertex L hc D r).equivalence.refl (x₀,i)
  exact ⟨fun i => ⟨i,(ee i i).2 (h i)⟩,fun i => ⟨i,(ee i i).2 (h i)⟩⟩

/-- Lower at an arbitrary good fixed raw prefix, for a given aligned
relative hierarchy. The map really extends the raw prefix. -/
theorem anchoredIntervalLowerOfLayout {a γ θ : Ordinal.{u}} (L : LadderSystem.{u})
    (D : DiagramSpec a) (At : AddressAtlas D) (F : TailLayout L D γ) (hc : Countable (Iio a))
    (x₀ : Diagram D) (G : goodAnchoring D γ x₀) (hγ : γ < θ) (hθ : θ ≤ a) :
    ∃ f : (FS L (θ-γ)).carrier → PrefixClass D γ x₀, Measurable f ∧
      (∀ x y, (FS L (θ-γ)).rel x y ↔ Prefix D θ (f x).1 (f y).1) ∧
      ∀ x (r : Rank a), r.1 < γ → (f x).1 r = x₀ r := by
  let f (x : (FS L (θ-γ)).carrier) : PrefixClass D γ x₀ :=
    ⟨anchoredDiagrams L D At F x₀ G x,anchoredDiagrams_prefix L D At F hc x₀ G x⟩
  refine ⟨f,(anchoredDiagrams_measurable L D At F x₀ G).subtype_mk,fun x y => ?_,
    fun x r hr => anchoredDiagrams_extends L D At F x₀ G x r hr⟩
  have hpos : 0 < θ-γ := (Ordinal.lt_sub).2 (by simpa only [add_zero] using hγ)
  exact ((bankPrefix_top hpos x y).symm).trans (anchoredPreservesCut L D At F hc x₀ G hγ.le hθ le_rfl x y)
theorem scatterProduct (A B : ℕ → Code) (slot : ℕ → ℕ) (ha : Injective slot)
    (h : ∀ n, Reduces (A n) (B (slot n))) : Reduces (Product A) (Product B) := by
  classical
  choose g hg he using h
  let read := Function.invFun slot
  have hleft : LeftInverse read slot := Function.leftInverse_invFun ha
  let f (x : (Product A).carrier) (m : ℕ) : (B m).carrier :=
    if hm : slot (read m) = m then cast (congrArg (fun k => (B k).carrier) hm) (g (read m) (x (read m)))
    else (B m).point
  have f_at (x) (n) : f x (slot n) = g n (x n) := by
    unfold f
    rw [hleft n]
    simp
  have hf : Measurable f := by
    apply measurable_pi_iff.2
    intro m
    by_cases hm : slot (read m) = m
    · rw [← hm]
      have e : (fun x : (Product A).carrier => f x (slot (read m))) =
          fun x => g (read m) (x (read m)) := funext fun x => f_at x (read m)
      rw [e]
      exact (hg (read m)).comp (measurable_pi_apply (read m))
    · have e : (fun x : (Product A).carrier => f x m) = fun _ => (B m).point :=
        funext fun _ => dite_eq_right hm
      rw [e]
      exact measurable_const
  refine ⟨f,hf,fun x y => ?_⟩
  change (∀ n, (A n).rel (x n) (y n)) ↔ ∀ m, (B m).rel (f x m) (f y m)
  constructor
  · intro hxy m
    by_cases hm : slot (read m) = m
    · rw [← hm,f_at,f_at]
      exact (he (read m) _ _).1 (hxy _)
    · have ex : f x m = (B m).point := dite_eq_right hm
      have ey : f y m = (B m).point := dite_eq_right hm
      rw [ex,ey]
      exact (B m).equiv.refl _
  · intro hxy n
    have h := hxy (slot n)
    rw [f_at,f_at] at h
    exact (he n _ _).2 h

def increaseIndices (e : ℕ → ℕ) : ℕ → ℕ
  | 0 => e 0
  | n+1 => max (increaseIndices e n + 1) (e (n+1))

theorem increaseIndices_mono (e : ℕ → ℕ) : StrictMono (increaseIndices e) :=
  strictMono_nat_of_lt_succ (fun n =>
    (Nat.lt_succ_self (increaseIndices e n)).trans_le (le_max_left _ _))

theorem le_increaseIndices (e : ℕ → ℕ) (n : ℕ) : e n ≤ increaseIndices e n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_right _ _

/-- A change of fixed cofinal ladder systems changes no countable
Friedman--Stanley degree. Injective tail placement keeps all source
tests, and unused product coordinates are filled by constants. -/
theorem fsChangeLadders (L M : LadderSystem.{u}) (a : Ordinal.{u}) :
    Countable (Iio a) → Reduces (FS L a) (FS M a) := by
  induction a using Ordinal.limitRecOn with
  | zero =>
    intro _
    rw [fs_zero,fs_zero]
    exact Reduces.refl _
  | add_one a ih =>
    intro hc
    rw [fs_add_one,fs_add_one]
    exact jump_reduces (ih (countableOrdinalDown hc le_self_add))
  | limit a hl ih =>
    intro hc
    have he (n) : ∃ m, (L.stages a hl n).1 ≤ (M.stages a hl m).1 :=
      M.cofinal a hl hc _ (L.stages a hl n).2
    choose e he using he
    let slot := increaseIndices e
    have ha : Injective slot := (increaseIndices_mono e).injective
    have hh (n) : Reduces (FS L (L.stages a hl n).1) (FS M (M.stages a hl (slot n)).1) := by
      have h₁ := ih _ (L.stages a hl n).2 (countableOrdinalDown hc (L.stages a hl n).2.le)
      have h₂ : (L.stages a hl n).1 ≤ (M.stages a hl (slot n)).1 :=
        (he n).trans ((M.increasing a hl).monotone (le_increaseIndices e n))
      exact h₁.trans (fsMono M _ (countableOrdinalDown hc (M.stages a hl _).2.le) _ h₂)
    rw [fs_limit L hl,fs_limit M hl]
    exact scatterProduct (fun n => FS L (L.stages a hl n).1)
      (fun n => FS M (M.stages a hl n).1) slot ha hh


theorem anchoredIntervalLowerPrinted {L : LadderSystem.{u}} {a γ θ : Ordinal.{u}}
    (hc : Countable (Iio a)) (S : PrintedSchedule L a)
    (x₀ : Diagram (printedDiagramSpec S)) (G : goodAnchoring (printedDiagramSpec S) γ x₀)
    (hγ : γ < θ) (hθ : θ ≤ a) :
    ∃ f : (FS L (θ-γ)).carrier → PrefixClass (printedDiagramSpec S) γ x₀, Measurable f ∧
      (∀ x y, (FS L (θ-γ)).rel x y ↔ Prefix (printedDiagramSpec S) θ (f x).1 (f y).1) ∧
      ∀ x (r : Rank a), r.1 < γ → (f x).1 r = x₀ r := by
  let M := shiftedLadders L a γ hc
  obtain ⟨g,hg,hcmp,hfixed⟩ := anchoredIntervalLowerOfLayout M (printedDiagramSpec S)
    (printedDiagramAddressData S).atlas (printedTailLayout L hc S) hc x₀ G hγ hθ
  obtain ⟨f,hf,hfCmp⟩ := fsChangeLadders L M (θ-γ)
    (countableOrdinalDown hc ((Ordinal.sub_le_self _ _).trans hθ))
  exact ⟨g ∘ f,hg.comp hf,fun x y => (hfCmp x y).trans (hcmp (f x) (f y)),
    fun x r hr => hfixed (f x) r hr⟩

/-- The two degree bounds for any good fixed prefix, with both maps
using the original chosen Friedman--Stanley hierarchy. The lower map
extends the fixed raw prefix, not merely its equivalence class. -/
theorem printedRawIntervalDegree {L : LadderSystem.{u}} {a γ θ : Ordinal.{u}}
    (hc : Countable (Iio a)) (S : PrintedSchedule L a)
    (x₀ : Diagram (printedDiagramSpec S)) (G : goodAnchoring (printedDiagramSpec S) γ x₀)
    (hγ : γ < θ) (hθ : θ ≤ a) :
    (∃ f : (FS L (θ-γ)).carrier → PrefixClass (printedDiagramSpec S) γ x₀, Measurable f ∧
      (∀ x y, (FS L (θ-γ)).rel x y ↔ Prefix (printedDiagramSpec S) θ (f x).1 (f y).1) ∧
      ∀ x (r : Rank a), r.1 < γ → (f x).1 r = x₀ r) ∧
    (∃ f : PrefixClass (printedDiagramSpec S) γ x₀ → (FS L (θ-γ)).carrier, Measurable f ∧
      ∀ x y, Prefix (printedDiagramSpec S) θ x.1 y.1 ↔ (FS L (θ-γ)).rel (f x) (f y)) := by
  refine ⟨anchoredIntervalLowerPrinted hc S x₀ G hγ hθ,?_⟩
  have hn := Ordinal.sub_ne_zero_iff_lt.2 hγ
  have h := wholePrefixClassUpper L hc (printedDiagramSpec S) γ θ hθ x₀
  rw [IntervalCode, ite_eq_right hn] at h
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,hf,he⟩

theorem zeroIntervalTrivial {L : LadderSystem.{u}} {a γ : Ordinal.{u}} (hc : Countable (Iio a))
    (D : DiagramSpec a) (x₀ : Diagram D) (x y : PrefixClass D γ x₀) :
    Prefix D γ x.1 y.1 :=
  (prefixEquivalence L hc D γ).trans x.2 ((prefixEquivalence L hc D γ).symm y.2)

theorem entryEquality_of_shapeEq {a : Ordinal.{u}} {r : Rank a} (shape : Shape r)
    (prev : ∀ _q : Before r, ℕ → ℕ → Prop)
    (hprev : ∀ p i j, prev p i j → i = j)
    {x y : shape.Entry} {i j : ℕ} (h : shapeEq shape prev x y i j) : x = y := by
  cases shape with
  | base => exact h
  | successor p _ _ =>
    funext k
    have hxy (hn : x k = true) : y k = true := by
      obtain ⟨m,hm,hkm⟩ := h.1.1 k hn
      exact (hprev p k m hkm).symm ▸ hm
    have hyx (hm : y k = true) : x k = true := by
      obtain ⟨n,hn,hnk⟩ := h.1.2 k hm
      exact (hprev p n k hnk) ▸ hn
    cases hx : x k <;> cases hy : y k <;> simp_all
  | limit _ ladder code =>
    funext n
    have e := (code n).injective (hprev (ladder n) _ _ (h n))
    exact congrFun e (Fin.last n)

theorem vertexInjective_of_distinctRawPrefix {a γ : Ordinal.{u}} (D : DiagramSpec a)
    (x : Diagram D) (h : ∀ r : Rank a, r.1 < γ → Injective (x r)) :
    ∀ (r : Rank a), r.1 < γ → ∀ i j, vertexEq D x x r i j → i = j := by
  have wf : WellFounded (fun r s : Rank a => r.1 < s.1) := InvImage.wf Subtype.val wellFounded_lt
  intro r
  induction r using wf.induction with
  | h r ih =>
    intro hr i j hj
    apply h r hr
    apply entryEquality_of_shapeEq (D.shape r) (fun q => vertexEq D x x q.1)
      (fun p => ih p.1 p.2 (p.2.trans hr))
    exact (vertexEq_unfold D x x r i j).1 hj

theorem goodAnchoring_of_distinctRawPrefix {a γ : Ordinal.{u}} (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (D : DiagramSpec a) (x : Diagram D)
    (h : ∀ r : Rank a, r.1 < γ → Injective (x r)) : goodAnchoring D γ x := by
  have hv := vertexInjective_of_distinctRawPrefix D x h
  intro r he
  cases E : D.shape r with
  | base => trivial
  | successor p _ _ =>
    refine ⟨id,fun i j => ⟨hv p.1 (p.2.trans_eq he) i j,?_⟩⟩
    rintro rfl
    exact (readsFullVertex L hc D p.1).equivalence.refl (x,i)
  | limit _ ladder _ =>
    intro n i j
    refine ⟨hv (ladder n).1 ((ladder n).2.trans_eq he) i j,?_⟩
    rintro rfl
    exact (readsFullVertex L hc D (ladder n).1).equivalence.refl (x,i)

def distinctEntry {a : Ordinal.{u}} {r : Rank a} (s : Shape r) (n : ℕ) : s.Entry :=
  match s with
  | .base _ => fun k => decide (k = n)
  | .successor _ _ _ => fun k => decide (k = n)
  | .limit _ _ _ => fun _ => n

theorem distinctEntry_injective {a : Ordinal.{u}} {r : Rank a} (s : Shape r) :
    Injective (distinctEntry s) := by
  intro i j h
  cases s with
  | base =>
    have ht := congrFun h i
    exact of_decide_eq_true (ht.symm.trans (by simp [distinctEntry]))
  | successor =>
    have ht := congrFun h i
    exact of_decide_eq_true (ht.symm.trans (by simp [distinctEntry]))
  | limit =>
    exact congrFun h 0

def globallyDistinctDiagram {a : Ordinal.{u}} (D : DiagramSpec a) : Diagram D :=
  fun r => distinctEntry (D.shape r)

instance shapeEntryTopological {a : Ordinal.{u}} {r : Rank a} (s : Shape r) :
    TopologicalSpace s.Entry := by
  cases s with
  | base => exact inferInstanceAs (TopologicalSpace (ℕ → Bool))
  | successor => exact inferInstanceAs (TopologicalSpace (ℕ → Bool))
  | limit => exact inferInstanceAs (TopologicalSpace (ℕ → ℕ))

instance shapeEntryT2 {a : Ordinal.{u}} {r : Rank a} (s : Shape r) : T2Space s.Entry := by
  cases s with
  | base => exact inferInstanceAs (T2Space (ℕ → Bool))
  | successor => exact inferInstanceAs (T2Space (ℕ → Bool))
  | limit => exact inferInstanceAs (T2Space (ℕ → ℕ))

open Filter Topology

def entryPerturb {a : Ordinal.{u}} {r : Rank a} (s : Shape r) (x y : s.Entry) (n : ℕ) : s.Entry :=
  match s with
  | .base _ => Function.update x n (! y n)
  | .successor _ _ _ => Function.update x n (! y n)
  | .limit _ _ _ => Function.update x n (y n + 1)

theorem entryPerturb_ne {a : Ordinal.{u}} {r : Rank a} (s : Shape r) (x y : s.Entry) (n : ℕ) :
    entryPerturb s x y n ≠ y := by
  intro e
  cases s with
  | base =>
    have h := congrFun e n
    change Function.update x n (! y n) n = y n at h
    rw [Function.update_self] at h
    cases h' : y n <;> simp [h'] at h
  | successor =>
    have h := congrFun e n
    change Function.update x n (! y n) n = y n at h
    rw [Function.update_self] at h
    cases h' : y n <;> simp [h'] at h
  | limit =>
    have h := congrFun e n
    change Function.update x n (y n+1) n = y n at h
    rw [Function.update_self] at h
    exact Nat.succ_ne_self _ h

theorem entryPerturb_tendsto {a : Ordinal.{u}} {r : Rank a} (s : Shape r) (x y : s.Entry) :
    Tendsto (entryPerturb s x y) atTop (𝓝 x) := by
  cases s
  all_goals
    apply tendsto_pi_nhds.2
    intro j
    have h : (fun n => entryPerturb _ x y n j) =ᶠ[atTop] (fun _ => x j) := by
      filter_upwards [eventually_gt_atTop j] with n hn
      simp [entryPerturb,Function.update_of_ne (ne_of_lt hn)]
    exact (tendsto_congr' h).2 tendsto_const_nhds

theorem genericDistinctEntries {ι : Type*} [Countable ι] {a : Ordinal.{u}}
    (rank : ι → Rank a) (shape : ∀ i, Shape (rank i)) :
    ∀ᶠ x : ∀ i, ℕ → (shape i).Entry in residual _, ∀ i, Injective (x i) := by
  classical
  have hpair (i : ι) (p q : ℕ) :
      ∀ᶠ x : ∀ i, ℕ → (shape i).Entry in residual _, p ≠ q → x i p ≠ x i q := by
    by_cases hpq : p = q
    · exact .of_forall (fun _ h => (h hpq).elim)
    · let S : Set (∀ i, ℕ → (shape i).Entry) := {x | x i p ≠ x i q}
      have ho : IsOpen S :=
        (isClosed_eq ((continuous_apply p).comp (continuous_apply i))
          ((continuous_apply q).comp (continuous_apply i))).isOpen_compl
      have hd : Dense S := by
        intro x
        let f (n : ℕ) := Function.update x i
          (Function.update (x i) p (entryPerturb (shape i) (x i p) (x i q) n))
        have ht : Tendsto f atTop (𝓝 x) := by
          apply tendsto_pi_nhds.2
          intro k
          by_cases hk : k = i
          · subst k
            apply tendsto_pi_nhds.2
            intro j
            by_cases hj : j = p
            · subst j
              simpa only [f,Function.update_self] using entryPerturb_tendsto (shape i) (x i p) (x i q)
            · simp only [f,Function.update_self,Function.update_of_ne hj]
              exact tendsto_const_nhds
          · simp only [f,Function.update_of_ne hk]
            exact tendsto_const_nhds
        apply mem_closure_of_tendsto ht
        exact .of_forall fun n => by
          change f n i p ≠ f n i q
          simpa only [f,Function.update_self,Function.update_of_ne (Ne.symm hpq)] using
            entryPerturb_ne (shape i) (x i p) (x i q) n
      have hS : ∀ᶠ x in residual _, x ∈ S := residual_of_dense_open ho hd
      exact hS.mono (fun x h _ => h)
  have H := eventually_countable_forall.2 fun i => eventually_countable_forall.2 fun p =>
    eventually_countable_forall.2 fun q => hpair i p q
  exact H.mono (fun x h i p q e => by_contra fun hpq => h i p q hpq e)

abbrev RawPrefix {a : Ordinal.{u}} (D : DiagramSpec a) (γ : Ordinal.{u}) :=
  ∀ r : {r : Rank a // r.1 < γ}, ℕ → (D.shape r.1).Entry

def completeRawPrefix {a γ : Ordinal.{u}} (D : DiagramSpec a) (x : RawPrefix D γ) : Diagram D := by
  classical
  exact fun r => if h : r.1 < γ then x ⟨r,h⟩ else diagramDefault D r

/-- The good-prefix hypothesis of the interval theorem holds on a
comeager subset of the actual raw prefix product. -/
theorem goodRawPrefixesComeager {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (hc : Countable (Iio a)) (D : DiagramSpec a) (γ : Ordinal.{u}) :
    ∀ᶠ x : RawPrefix D γ in residual _, goodAnchoring D γ (completeRawPrefix D x) := by
  have := hc
  have h := genericDistinctEntries (fun r : {r : Rank a // r.1 < γ} => r.1)
    (fun r => D.shape r.1)
  refine h.mono (fun x hx => goodAnchoring_of_distinctRawPrefix L hc D _ (fun r hr => ?_))
  simpa only [completeRawPrefix,dite_eq_left hr] using hx ⟨r,hr⟩

end
end InvariantsUniversality.Chapter4.Interval
