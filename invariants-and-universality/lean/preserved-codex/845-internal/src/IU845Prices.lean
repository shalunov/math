import IU845Countable
namespace IU845
universe u
variable {M : Type u} [L.Structure M] {b : Base M}
variable {A B D' U V T w C coin z o Y q μ ρ p f h : M} {x : Fr b}

/-- A comparison of lower cuts, p times A is bounded by B. -/
def Priced (w p A B : M) := ∀ r, r ∈ₘ A → ∃ t, t ∈ₘ B ∧ ProductBelow w p r t

theorem priced_iff (c : Code p x) (ha : Good b A) (hb : Good b B) :
    Priced b.w p A B ↔ Lower A B x := by
  constructor
  · rintro h r ⟨v,va,d⟩
    obtain ⟨t,tb,prod⟩ := h v va
    obtain ⟨z,e⟩ := codeFrac b (hb.1 _ tb)
    exact hb.down ⟨t,tb,e⟩ ((c.prod d e).mp prod).le
  · intro h v va
    obtain ⟨r,d⟩ := codeFrac b (ha.1 _ va)
    obtain ⟨z,⟨t,tb,e⟩,l⟩ := hb.round (h r ⟨v,va,d⟩)
    exact ⟨t,tb,(c.prod d e).mpr l⟩

theorem CutSum.subs (s : CutSum w A B D') : Sub A D' ∧ Sub B D' := by
  rcases s with ⟨e,rfl⟩|⟨e,rfl⟩|⟨_,_,_,h,g,_⟩
  · exact ⟨fun x h => (e x h).elim,fun _ h => h⟩
  · exact ⟨fun _ h => h,fun x h => (e x h).elim⟩
  · exact ⟨h,g⟩

theorem Priced.add (c : Code p x) (ha : Good b A) (hb : Good b B) (hd : Good b D')
    (hu : Good b U) (hv : Good b V) (ht : Good b T)
    (h : Priced b.w p A U) (g : Priced b.w p B V)
    (s : CutSum b.w A B D') (e : CutSum b.w U V T) : Priced b.w p D' T := by
  by_cases na : EmptySet A
  · have db : Sub D' B := by
      rcases s with ⟨_,rfl⟩|⟨_,rfl⟩|⟨a,_⟩
      · exact fun _ h => h
      · exact fun i k => (na i k).elim
      · exact (a na).elim
    intro r rd
    obtain ⟨t,tv,u⟩ := g r (db r rd)
    exact ⟨t,e.subs.2 t tv,u⟩
  by_cases nb : EmptySet B
  · have da : Sub D' A := by
      rcases s with ⟨a,_⟩|⟨_,rfl⟩|⟨_,t,_⟩
      · exact (na a).elim
      · exact fun _ h => h
      · exact (t nb).elim
    intro r rd
    obtain ⟨t,tu,u⟩ := h r (da r rd)
    exact ⟨t,e.subs.1 t tu,u⟩
  have nu : ¬ EmptySet U := by
    intro bad
    apply na
    intro i ia
    obtain ⟨t,tu,_⟩ := h i ia
    exact bad t tu
  have nv : ¬ EmptySet V := by
    intro bad
    apply nb
    intro i ib
    obtain ⟨t,tv,_⟩ := g i ib
    exact bad t tv
  apply (priced_iff c hd ht).mpr
  intro r hr
  obtain ⟨a,v,aa,vb,l⟩ := (s.sumAt ha hb na nb r).mp hr
  have t := (e.sumAt hu hv nu nv).combine hu
    ((priced_iff c ha hu).mp h a aa) ((priced_iff c hb hv).mp g v vb)
  rw [← mul_add] at t
  exact ht.down t (mul_le_mul_of_nonneg_left l.le (Fr.nn x))

theorem lawZero (Z : ZF M) (s : Scope w C coin z o Y q)
    (h : FiniteLaw w μ (Borel w C)) : At μ z z := by
  obtain ⟨t,zt⟩ := h.1.get (scopeEmptyValue Z s).1
  exact Z.emptyEq (h.2.1 _ _ s.2.2.2.1 zt) s.2.2.2.1 ▸ zt

theorem law_zero_test (Z : ZF M) (hz : EmptySet z) (law : FiniteLaw w μ (Borel w C))
    (a : At μ A V)
    (e : ∀ p, Frac w p → (∃ i j, OP i j p ∧ ¬ EmptySet i) → ¬ p ∈ₘ V) :
    At μ A z := by
  have empty : EmptySet V := by
    by_contra bad
    obtain ⟨p,pv,k,l⟩ := (law.1.pair a).2.positive bad
    exact e p k l pv
  exact Z.emptyEq empty hz ▸ a

/-- Increasing Borel unions are detected by each strict lower test.
No cofinality or standardness of the external naturals is used. -/
theorem increasing_test (Z : ZF M) (s : Scope w C coin z o Y q)
    (law : FiniteLaw w μ (Borel w C)) (g : BorelSequence w C f)
    (inc : ∀ i j A B, i ∈ₘ j → At f i A → At f j B → Sub A B)
    (un : SeqUnion f A) (av : At μ A V) (pv : p ∈ₘ V) :
    ∃ i B u', At f i B ∧ At μ B u' ∧ p ∈ₘ u' := by
  obtain ⟨h,ph⟩ := partial_graph Z s law g
  obtain ⟨i,t,it,pt⟩ := (partial_limit Z s law g un av ph p).mp pv
  have iw := (ph.1.pair it).1
  obtain ⟨B,ib⟩ := Graph.get g iw
  obtain ⟨u',bu⟩ := law.1.get (Graph.pair g ib).2
  obtain ⟨D,init,_,dt⟩ := (ph.2 i iw t).mp it
  refine ⟨i,B,u',ib,bu,law.mono Z s.1 dt bu ?_ p pt⟩
  intro r rd
  obtain ⟨j,S,ji,js,rs⟩ := (init r).mp rd
  exact inc j i S B ji js ib r rs

set_option maxHeartbeats 1000000 in
/-- Price bounds for an internal sequence of terms pass to the union.
Budget values and the partial sums of the selected terms are both
objects in the membership structure. -/
theorem priced_union (Z : ZF M) (s : Scope w C coin z o Y q)
    (law : FiniteLaw w μ (Borel w C)) (g : BorelSequence w C f)
    (dis : PairwiseDisjoint f) {x' : Fr (⟨Z,w,s.1⟩ : Base M)} (c : Code p x')
    {bill : M} (gr : Graph bill (fun i => i ∈ₘ w) (UnitCut w))
    (le : ∀ i v, At bill i v → Sub v T)
    (step : ∀ i j B v r t, Succ i j → At f i B → At μ B v → At bill i r → At bill j t →
      ∃ u', UnitCut w u' ∧ Priced w p v u' ∧ CutSum w r u' t) :
    ∃ A v, SeqUnion f A ∧ At μ A v ∧ Priced w p v T := by
  obtain ⟨A,v,h,un,_,av,_,ph,hz,add,lim⟩ := law.countable Z s f g dis
  have all : ∀ i, i ∈ₘ w → ∀ t r, At h i t → At bill i r → Priced w p t r := by
    apply Z.omegaInd s.1 (fun i => ∀ t r, At h i t → At bill i r → Priced w p t r)
    · unfold Priced
      repeat' first
        | apply dProductBelow
        | apply dAt
        | apply dMem
        | apply dAnd
        | apply dImp
        | apply dAll
        | apply dEx
        | apply atomParam
        | apply atomVar
    · intro k ek t r ht _
      rw [Z.emptyEq ek s.2.2.2.1] at ht
      rw [ph.1.uniq ht hz]
      exact fun i iz => (s.2.2.2.1 i iz).elim
    · intro i iw ih j ij t r jt jr
      obtain ⟨B,ib⟩ := Graph.get g iw
      obtain ⟨d,bd⟩ := law.1.get (Graph.pair g ib).2
      obtain ⟨a,ia⟩ := ph.1.get iw
      obtain ⟨u',iu⟩ := gr.get iw
      obtain ⟨k,hk,bound,sum⟩ := step i j B d u' r ij ib bd iu jr
      exact Priced.add c (ph.1.pair ia).2 (law.1.pair bd).2 (ph.1.pair jt).2
        (gr.pair iu).2 hk (gr.pair jr).2 (ih a u' ia iu) bound (add i j B a d t ij ib bd ia jt) sum
  refine ⟨A,v,un,av,?_⟩
  intro a ha
  obtain ⟨i,t,it,at'⟩ := (lim a).mp ha
  have iw := (ph.1.pair it).1
  obtain ⟨r,ir⟩ := gr.get iw
  obtain ⟨u',ur,l⟩ := all i iw t r it ir a at'
  exact ⟨u',le i r ir u' ur,l⟩
end IU845
