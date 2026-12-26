import RankBound16410

/-! Internal well-order on pairs, ordered first by maximum, then
lexicographically. The only minima taken here are on definable sets. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {A k f r : M.obj}

theorem min_fiber (_ok : M.Ordinal k) (hf : M.Map f A k) {B : M.obj} (s : M.sub B A)
    (h : ∃ x, M.mem x B) :
    ∃ C, M.sub C B ∧ (∃ x, M.mem x C) ∧
      ∀ x y, M.mem x C → M.mem y B → (M.app f x = M.app f y ↔ M.mem y C) ∧
        ¬M.mem (M.app f y) (M.app f x) := by
  obtain ⟨U,hU⟩ := M.cut k (push f (M.env B))
    (fun t => ∃ x, M.mem x (t 2) ∧ M.atPair (t 1) x (t 0)) (by sets16410)
  change ∀ i, M.mem i U ↔ M.mem i k ∧ ∃ x, M.mem x B ∧ M.atPair f x i at hU
  obtain ⟨x,hx⟩ := h
  obtain ⟨i,hi,l⟩ := M.laws.foundation U (nonempty_set
    ((hU _).mpr ⟨(hf.2 _ (s _ hx)).1,x,hx,(hf.2 _ (s _ hx)).2⟩))
  obtain ⟨_,y,hy,ey⟩ := (hU i).mp hi
  obtain ⟨C,hC⟩ := M.cut B (push f (M.env i))
    (fun t => M.atPair (t 1) (t 0) (t 2)) (by sets16410)
  refine ⟨C,fun _ p => ((hC _).mp p).1,⟨y,(hC y).mpr ⟨hy,ey⟩⟩,?_⟩
  intro a b ha hb
  have e : M.app f a = i := map_at hf ((hC _).mp ha).2
  rw [e]
  obtain ⟨u,v⟩ := hf.2 _ (s _ hb)
  exact ⟨⟨fun eq => (hC b).mpr ⟨hb,eq.symm ▸ v⟩,
    fun p => (map_at hf ((hC b).mp p).2).symm⟩,fun lt => l _ lt ((hU _).mpr ⟨u,b,hb,v⟩)⟩

theorem lex_order {d g : M.obj} (ok : M.Ordinal k)
    (hd : M.Map d A k) (hf : M.Map f A k) (hg : M.Map g A k)
    (sep : ∀ x y, M.mem x A → M.mem y A → M.app f x = M.app f y → M.app g x = M.app g y → x = y) :
    ∃ r, M.WellOrder A r ∧ ∀ x y, M.mem x A → M.mem y A → M.atPair r x y →
      M.app d x = M.app d y ∨ M.mem (M.app d x) (M.app d y) := by
  let lt (x y : M.obj) := M.mem (M.app d x) (M.app d y) ∨ M.app d x = M.app d y ∧
    (M.mem (M.app f x) (M.app f y) ∨ M.app f x = M.app f y ∧ M.mem (M.app g x) (M.app g y))
  obtain ⟨R,hR⟩ := M.relate A A (push d (push f (M.env g)))
    (fun s => ∃ a b c i j l, M.atPair (s 2) (s 0) a ∧ M.atPair (s 3) (s 0) b ∧
      M.atPair (s 4) (s 0) c ∧ M.atPair (s 2) (s 1) i ∧ M.atPair (s 3) (s 1) j ∧
      M.atPair (s 4) (s 1) l ∧ (M.mem a i ∨ a = i ∧ (M.mem b j ∨ b = j ∧ M.mem c l)))
      (by sets16410)
  have iffR (x y) (hx : M.mem x A) (hy : M.mem y A) : M.atPair R x y ↔ lt x y := by
    refine (hR.2 _ _ hx hy).trans ?_
    constructor
    · rintro ⟨a,b,c,i,j,l,p,q,t,u,v,w,h⟩
      change M.atPair d x a at p
      change M.atPair f x b at q
      change M.atPair g x c at t
      change M.atPair d y i at u
      change M.atPair f y j at v
      change M.atPair g y l at w
      unfold lt
      rw [map_at hd p,map_at hf q,map_at hg t,map_at hd u,map_at hf v,map_at hg w]
      exact h
    · exact fun h => ⟨_,_,_,_,_,_,(hd.2 _ hx).2,(hf.2 _ hx).2,(hg.2 _ hx).2,
        (hd.2 _ hy).2,(hf.2 _ hy).2,(hg.2 _ hy).2,h⟩
  refine ⟨R,⟨?_,?_,?_⟩,fun x y hx hy h =>
    ((iffR _ _ hx hy).mp h).elim Or.inr (fun t => .inl t.1)⟩
  · intro x y hx hy
    rw [iffR _ _ hx hy,iffR _ _ hy hx]
    rcases ok.2.2 _ _ (hd.2 _ hx).1 (hd.2 _ hy).1 with e|e|e
    · rcases ok.2.2 _ _ (hf.2 _ hx).1 (hf.2 _ hy).1 with a|a|a
      · rcases ok.2.2 _ _ (hg.2 _ hx).1 (hg.2 _ hy).1 with b|b|b
        · exact .inl (sep _ _ hx hy a b)
        · exact .inr (.inl (.inr ⟨e,.inr ⟨a,b⟩⟩))
        · exact .inr (.inr (.inr ⟨e.symm,.inr ⟨a.symm,b⟩⟩))
      · exact .inr (.inl (.inr ⟨e,.inl a⟩))
      · exact .inr (.inr (.inr ⟨e.symm,.inl a⟩))
    · exact .inr (.inl (.inl e))
    · exact .inr (.inr (.inl e))
  · intro x hx h
    rcases (iffR _ _ hx hx).mp h with e|⟨_,e|⟨_,e⟩⟩ <;> exact not_self M _ e
  · intro B sub h
    obtain ⟨C,s,hc,a⟩ := min_fiber ok hd sub h
    obtain ⟨D,t,hb,b⟩ := min_fiber ok hf (fun z p => sub z (s z p)) hc
    obtain ⟨E,u,⟨x,hx⟩,c⟩ := min_fiber ok hg (fun z p => sub z (s z (t z p))) hb
    have hD := u x hx
    have hC := t x hD
    refine ⟨x,s x hC,?_⟩
    intro y hy hlt
    rcases (iffR _ _ (sub _ hy) (sub _ (s _ hC))).mp hlt with e|⟨e,p⟩
    · exact (a _ _ hC hy).2 e
    have yC := (a _ _ hC hy).1.mp e.symm
    rcases p with e|⟨e,p⟩
    · exact (b _ _ hD yC).2 e
    exact (c _ _ hx ((b _ _ hD yC).1.mp e.symm)).2 p

end IU16410.ZFCModel
