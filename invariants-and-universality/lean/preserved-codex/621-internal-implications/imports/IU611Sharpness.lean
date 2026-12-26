import IU611OrdinalCodes

/-! Sharpness of the bound at W, including its inclusion in HC. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open IU16410
namespace IU611
universe u
variable {M : Sets.{u}} [z : ZF M]

local infixl:80 " ◃ " => get M
open F T
variable {B f x y : M.obj}

variable {a p s c q w : M.obj}

theorem leastLabel {P : M.obj → M.obj → Prop} (dp : DefRel M P)
    (ht : ∀ x, M.mem x a → ∃ n, M.mem n M.omega ∧ P x n)
    (hu : ∀ x y n, P x n → P y n → x = y) : M.AtMost a M.omega := by
  obtain ⟨p,s,hp⟩ := dp
  let Q := fun x n => P x n ∧ ∀ j, M.mem j n → ¬ P x j
  have dq : DefRel M Q := by
    let r := liftRen (fun n => n+1)
    refine ⟨conj p (.all (.imp (.mem 0 1) (neg (ren r p)))),s,fun x n => ?_⟩
    have he (i) : (ren r p).holds M.mem (push i (push n (push x s))) ↔ P x i := by
      refine (renH p ?_).trans (hp x i)
      rintro (_ | i)
      all_goals rfl
    simp [he,Q,hp,push]
  have total (x) (hx : M.mem x a) : ∃ n, M.mem n M.omega ∧ Q x n := by
    obtain ⟨n,hn,h⟩ := ht x hx
    obtain ⟨j,hj,k,hm⟩ := minimal (P := P x) ⟨p,push x s,fun i => hp x i⟩ hn h
    exact ⟨j,hj,k,fun i hi => hm i (omegaTrans M _ hj i hi) hi⟩
  have uniq (x) (_ : M.mem x a) (i j) (hi : M.mem i M.omega) (hj : M.mem j M.omega)
      (h : Q x i) (k : Q x j) : i = j := by
    rcases (omegaOrdinal M).2.2 i j hi hj with e|e|e
    · exact e
    · exact (k.2 _ e h.1).elim
    exact (h.2 _ e k.1).elim
  obtain ⟨f,hf,h⟩ := makeGraph dq total uniq
  exact ⟨_,hf,fun x y hx hy e => hu x y _ (h x hx).1 (e.symm ▸ (h y hy).1)⟩

def Label (M : Sets.{u}) (a p f s x n : M.obj) :=
  (x = a ∧ n = M.empty) ∨
  (M.mem x a ∧ n = M.succ (get M (get M p M.empty) (get M f x))) ∨
  ∃ i e, M.mem i a ∧ M.mem x i ∧ Records M p i (get M s (get M f i)) e ∧
    n = M.succ (get M (get M p M.one) (get M (get M p (get M f i)) (get M e x)))

theorem defLabel (a p f s : M.obj) : DefRel M (Label M a p f s) := by
  let inside := ex (ex (ex (conj (T.eq 0 (.app 8 (.app 7 2)))
    (conj (.mem 2 5) (conj (.mem 4 2) (conj (records 6 2 0 1 9 11)
      (T.eq 3 (.succ (.app (.app 6 11) (.app (.app 6 (.app 7 2)) (.app 1 4)))))))))))
  let member := conj (.mem 1 2) (T.eq 0 (.succ (.app (.app 3 7) (.app 4 1))))
  refine ⟨disj (conj (.eq 1 2) (blank 0)) (disj member inside),
    push a (push p (push f (push s (push M.omega (push M.empty (env M.one)))))),
    fun x n => ?_⟩
  simp [inside,member,records,Label,Records,eval,push,env,and_assoc]

theorem labelUnique (ha : M.sub a M.omegaOne) (hp : PairNat M p)
    (hf : M.Map f a M.omega) (hi : M.InjOn f a) (s : M.obj) :
    ∀ x y n, Label M a p f s x n → Label M a p f s y n → x = y := by
  have h0 := z.infinity.1.1
  have h1 : M.mem M.one M.omega := z.infinity.1.2 _ h0
  have unique (i j k l) (h : M.mem i M.omega) (k' : M.mem j M.omega)
      (l' : M.mem k M.omega) (m : M.mem l M.omega)
      (eq : M.succ (p ◃ i ◃ j) = M.succ (p ◃ k ◃ l)) : i = k ∧ j = l :=
    hp.2 i j k l h k' l' m (succEq (hp.1 _ _ h k') (hp.1 _ _ l' m) eq)
  rintro x y n h k
  rcases h with ⟨rfl,rfl⟩ | ⟨hx,rfl⟩ | ⟨i,e,hi',hx,he,rfl⟩ <;>
    rcases k with ⟨hy,eq⟩ | ⟨hy,eq⟩ | ⟨j,g,hj,hy,hg,eq⟩
  · exact hy.symm
  · exact (nonzero _ eq.symm).elim
  · exact (nonzero _ eq.symm).elim
  · exact (nonzero _ eq).elim
  · exact getInj hf hi hx hy
      (unique _ _ _ _ h0 (getVal hf hx) h0 (getVal hf hy) eq).2
  · exact (nonzero M.empty (unique _ _ _ _ h0 (getVal hf hx) h1
      (hp.1 _ _ (getVal hf hj) (getVal hg.1 hy)) eq).1.symm).elim
  · exact (nonzero _ eq).elim
  · exact (nonzero M.empty (unique _ _ _ _ h1 (hp.1 _ _ (getVal hf hi') (getVal he.1 hx))
      h0 (getVal hf hy) eq).1).elim
  have e' := (unique _ _ _ _ h1 (hp.1 _ _ (getVal hf hi') (getVal he.1 hx))
    h1 (hp.1 _ _ (getVal hf hj) (getVal hg.1 hy)) eq).2
  obtain ⟨u,v⟩ := hp.2 _ _ _ _ (getVal hf hi') (getVal he.1 hx)
    (getVal hf hj) (getVal hg.1 hy) e'
  have ij := getInj hf hi hi' hj u
  subst j
  have eg := recordsUnique hp (((z.omegaOne_spec _).mp (ha _ hi')).1) he hg
  subst g
  exact getInj he.1 he.2.1 hx hy v

theorem countableClosure (ad : AD M) (ha : M.sub a M.omegaOne) (h : M.AtMost a M.omega) :
    M.AtMost (closure M a) M.omega := by
  obtain ⟨p,hp⟩ := pairNatExists (M := M)
  obtain ⟨f,hf,hi⟩ := h
  obtain ⟨s,hs⟩ := selectedRecords ad p ha hf hi
  refine leastLabel (defLabel a p f s) ?_ (labelUnique ha hp hf hi s)
  intro x hx
  rcases closureMem.mp hx with rfl | h | ⟨i,hi',h⟩
  · exact ⟨_,z.infinity.1.1,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨_,z.infinity.1.2 _ (hp.1 _ _ z.infinity.1.1 (getVal hf h)),.inr (.inl ⟨h,rfl⟩)⟩
  obtain ⟨e,he⟩ := hs i hi'
  have hω := hp.1 _ _ (getVal hf hi') (getVal he.1 h)
  exact ⟨_,z.infinity.1.2 _ (hp.1 _ _ (z.infinity.1.2 _ z.infinity.1.1) hω),
    .inr (.inr ⟨i,e,hi',h,he,rfl⟩)⟩

theorem wSubHC (ad : AD M) (hw : IsW M w) : SubHC M w := by
  intro a ha
  obtain ⟨h,k⟩ := (hw a).mp ha
  exact ⟨_,closureTC (fun x hx => ((z.omegaOne_spec x).mp (h x hx)).1),
    countableClosure ad h k⟩

/-- All three properties at W, and implication (3) ⇒ (1) for arbitrary S.
Even the statement at W is interpreted inside the model. -/
theorem qhc_sharpness (ad : AD M) :
    ∃ c q w, Cantor M c ∧ Quotient M c q ∧ IsW M w ∧ SubHC M w ∧
      ¬ M.AtMost q w ∧ Simultaneous M w ∧ M.AtMost w w ∧
      ∀ s, M.AtMost s w → ¬ M.AtMost q s := by
  obtain ⟨c,q,w,hc,hq,hw⟩ := setsExist M
  obtain ⟨k,h⟩ := wAttains hw
  exact ⟨c,q,w,hc,hq,hw,wSubHC ad hw,noInjectionW ad hc hq hw,k,h,
    fun _ => qhc_three_to_one ad hc hq hw⟩

end IU611
