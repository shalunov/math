import SquareOrder16410

/-! Cardinal squares in an arbitrary public ZFCModel. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {A B k a b c d : M.obj}

theorem product_bound (hA : M.Product a b A) (hB : M.Product c d B)
    (h : M.AtMost a c) (q : M.AtMost b d) : M.AtMost A B := by
  obtain ⟨f,hf,i⟩ := h
  obtain ⟨g,hg,j⟩ := q
  obtain ⟨r,hr⟩ := M.relate A B (push f (M.env g))
    (fun s => ∃ x y u v, s 0 = M.ordered x y ∧ s 1 = M.ordered u v ∧
      M.atPair (s 2) x u ∧ M.atPair (s 3) y v) (by sets16410)
  apply disjoint_codes hr
  · intro z hz
    obtain ⟨x,y,hx,hy,rfl⟩ := (hA _).mp hz
    exact ⟨_,(hB _).mpr ⟨_,_,(hf.2 _ hx).1,(hg.2 _ hy).1,rfl⟩,x,y,_,_,rfl,rfl,
      (hf.2 _ hx).2,(hg.2 _ hy).2⟩
  · rintro l m n _ _ _ ⟨x,y,u,v,e,t,p,q⟩ ⟨z,w,s,b',e',t',p',q'⟩
    obtain ⟨eu,ev⟩ := ordered_inj (M := M) (t.symm.trans t')
    subst s b'
    have ex : x = z := i _ _ (pair_domain hf p).1 (pair_domain hf p').1
      ((map_at hf p).trans (map_at hf p').symm)
    have ey : y = w := j _ _ (pair_domain hg q).1 (pair_domain hg q').1
      ((map_at hg q).trans (map_at hg q').symm)
    subst z w
    exact e.trans e'.symm

theorem square_order (hA : M.Product k k A) (ok : M.Ordinal k) :
    ∃ r, M.WellOrder A r ∧ ∀ x, M.mem x A → ∃ m, M.mem m k ∧
      ∀ y, M.mem y A → M.atPair r y x → ∀ n, M.mem n k → M.mem m n →
        ∃ a b, M.mem a n ∧ M.mem b n ∧ y = M.ordered a b := by
  obtain ⟨P,hP⟩ := M.relate A k (M.env k)
    (fun s => ∃ y, s 0 = M.ordered (s 1) y) (by sets16410)
  obtain ⟨Q,hQ⟩ := M.relate A k (M.env k)
    (fun s => ∃ x, s 0 = M.ordered x (s 1)) (by sets16410)
  obtain ⟨f,hf,p⟩ := select hP fun z hz => by
    obtain ⟨x,y,hx,_,e⟩ := (hA _).mp hz
    exact ⟨x,hx,y,e⟩
  obtain ⟨g,hg,q⟩ := select hQ fun z hz => by
    obtain ⟨x,y,_,hy,e⟩ := (hA _).mp hz
    exact ⟨y,hy,x,e⟩
  have pair (x) (hx : M.mem x A) : x = M.ordered (M.app f x) (M.app g x) := by
    obtain ⟨y,e⟩ := p x hx
    obtain ⟨z,t⟩ := q x hx
    have ey : y = M.app g x := (ordered_inj (M := M) (e.symm.trans t)).2
    subst y
    exact e
  obtain ⟨D,hD⟩ := M.relate A k (push f (M.env g))
    (fun s => ∃ x y, M.atPair (s 2) (s 0) x ∧ M.atPair (s 3) (s 0) y ∧
      (x = s 1 ∨ M.mem x (s 1)) ∧ (y = s 1 ∨ M.mem y (s 1))) (by sets16410)
  obtain ⟨u,hu,ub⟩ := select hD fun z hz => by
    obtain ⟨ha,e⟩ := hf.2 _ hz
    obtain ⟨hb,t⟩ := hg.2 _ hz
    rcases ok.2.2 _ _ ha hb with v|v|v
    · exact ⟨_,hb,_,_,e,t,.inl v,.inl rfl⟩
    · exact ⟨_,hb,_,_,e,t,.inr v,.inl rfl⟩
    · exact ⟨_,ha,_,_,e,t,.inl rfl,.inr v⟩
  obtain ⟨r,w,le⟩ := lex_order ok hu hf hg fun x y hx hy ex ey =>
    (pair x hx).trans (by rw [ex,ey]; exact (pair _ hy).symm)
  refine ⟨r,w,?_⟩
  intro x hx
  refine ⟨_,(hu.2 _ hx).1,?_⟩
  intro y hy lt n hn h
  have t := ok.2.1 _ hn
  have yn : M.mem (M.app u y) n := (le _ _ hy hx lt).elim
    (fun e => e.symm ▸ h) fun v => t _ h _ v
  obtain ⟨a,b,pa,pb,la,lb⟩ := ub y hy
  refine ⟨a,b,la.elim (fun e => e.symm ▸ yn) (fun v => t _ yn _ v),
    lb.elim (fun e => e.symm ▸ yn) (fun v => t _ yn _ v),?_⟩
  exact (pair _ hy).trans ((congrArg (fun z => M.ordered z (M.app g y)) (map_at hf pa)).trans
    (congrArg (M.ordered a) (map_at hg pb)))

theorem D.card (M : ZFCModel.{u}) (k : Nat) : M.D (fun s => M.Card (s k)) := by
  unfold Sets.Card Sets.Ordinal Sets.isTrans
  sets16410

theorem D.product (M : ZFCModel.{u}) (a b c : Nat) :
    M.D (fun s => M.Product (s a) (s b) (s c)) := by
  unfold Sets.Product
  sets16410

theorem square (hk : M.InfiniteCard k) (hA : M.Product k k A) : M.AtMost A k := by
  apply Classical.byContradiction
  intro no
  obtain ⟨bad,hb⟩ := M.cut (M.succ k) (M.env M.omega)
    (fun s => (M.Card (s 0) ∧ (s 0 = s 1 ∨ M.mem (s 1) (s 0))) ∧
      ∃ C, M.Product (s 0) (s 0) C ∧ ¬ M.AtMost C (s 0))
    (by repeat first | apply D.card | apply D.product | apply D.atMost | apply D.atom |
                       apply D.equal | apply D.both | apply D.either | apply D.some | apply D.neg)
  change ∀ x, M.mem x bad ↔ M.mem x (M.succ k) ∧ M.InfiniteCard x ∧
    ∃ C, M.Product x x C ∧ ¬M.AtMost C x at hb
  obtain ⟨l,hl,min⟩ := M.laws.foundation bad (nonempty_set
    ((hb k).mpr ⟨(M.mem_succ _ _).mpr (.inr rfl),hk,A,hA,no⟩))
  obtain ⟨ll,il,C,hC,fail⟩ := (hb _).mp hl
  have ol := il.1.1
  rcases il.2 with eq|ωl
  · subst l
    exact fail (M.omega_square hC)
  obtain ⟨r,w,bound⟩ := square_order hC ol
  apply fail
  apply wellOrder_bound w ol
  intro x hx B sub before big
  obtain ⟨m,hm,prop⟩ := bound x hx
  obtain ⟨n,hn,lt⟩ := larger il hm
  obtain ⟨N,hN⟩ := M.cartesian n n
  have le : M.sub B N := fun y hy => (hN _).mpr (prop _ (sub _ hy) (before _ hy) _ hn lt)
  obtain ⟨d,cd,e,dl⟩ := initial (ord_mem ol hn)
  have dd : M.mem d l := dl.elim (fun t => t.symm ▸ hn) (fun t => ol.1 _ hn _ t)
  have small (u) (hu : M.mem u l) (iu : M.InfiniteCard u) (p : M.AtMost n u) : False := by
    obtain ⟨U,hU⟩ := M.cartesian u u
    apply min _ hu
    have uk : M.mem u k := ((M.mem_succ _ _).mp ll).elim
      (fun t => hk.1.1.1 _ t _ hu) (fun t => t ▸ hu)
    exact (hb u).mpr ⟨(M.mem_succ _ _).mpr (.inl uk),iu,U,hU,fun h =>
      smaller il.1 hu (trans big (trans (sub_bound le) (trans (product_bound hN hU p p) h)))⟩
  rcases ol.2.2 _ _ dd ωl with q|q|q
  · exact small d dd ⟨cd,.inl q⟩ (small_of_equinum e)
  · exact small M.omega ωl ⟨M.omega_card,.inl rfl⟩
      (trans (small_of_equinum e) (sub_bound (M.omega_ord.1 _ q)))
  · exact small d dd ⟨cd,.inr q⟩ (small_of_equinum e)

end IU16410.ZFCModel
