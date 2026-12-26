import CohenCCC16410

/-! Internal greedy independent sets. A partial solution records that
every earlier omitted element was blocked by a still earlier selected one. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {A c r u v : M.obj}

def Greedy (M : ZFCModel.{u}) (A r c u : M.obj) : Prop :=
  M.sub u A ∧
  (∀ x y, M.mem x u → M.mem y u → M.atPair c x y → x = y) ∧
  ∀ x y, M.mem x u → M.mem y A → M.atPair r y x →
    M.mem y u ∨ ∃ z, M.mem z u ∧ M.atPair r z y ∧ M.atPair c z y

theorem D.greedy (M : ZFCModel.{u}) (a r c u : Nat) :
    M.D (fun s => M.Greedy (s a) (s r) (s c) (s u)) := by
  unfold Greedy
  sets16410

theorem wellorder (M : ZFCModel.{u}) (A : M.obj) :
    ∃ r, M.WellOrder A r ∧ ∀ x y z, M.mem x A → M.mem y A → M.mem z A →
      M.atPair r x y → M.atPair r y z → M.atPair r x z := by
  obtain ⟨a,ha,f,hf,i,_⟩ := M.laws.choice A
  obtain ⟨r,hr⟩ := M.relate A A (M.env f)
    (fun s => ∃ b d, M.atPair (s 2) (s 0) b ∧ M.atPair (s 2) (s 1) d ∧ M.mem b d)
    (by sets16410)
  change M.Rel A A r (fun x y => ∃ b d, M.atPair f x b ∧ M.atPair f y d ∧ M.mem b d) at hr
  have rel (x y) (hx : M.mem x A) (hy : M.mem y A) :
      M.atPair r x y ↔ M.mem (M.app f x) (M.app f y) := by
    refine (hr.2 x y hx hy).trans ⟨?_,fun e => ⟨_,_,(hf.2 _ hx).2,(hf.2 _ hy).2,e⟩⟩
    rintro ⟨b,d,p,q,t⟩
    rw [map_at hf p,map_at hf q]
    exact t
  refine ⟨r,⟨?_,fun x hx h => not_self M _ ((rel _ _ hx hx).mp h),?_⟩,?_⟩
  · intro x y hx hy
    rw [rel _ _ hx hy,rel _ _ hy hx]
    exact (ha.2.2 _ _ (hf.2 _ hx).1 (hf.2 _ hy).1).imp_left (i x y hx hy)
  · intro B s non
    obtain ⟨C,t,⟨x,hx⟩,min⟩ := min_fiber ha hf s non
    exact ⟨x,t x hx,fun y hy lt => (min x y hx hy).2 ((rel _ _ (s _ hy) (s _ (t x hx))).mp lt)⟩
  · intro x y z hx hy hz e d
    exact (rel _ _ hx hz).mpr (ha.2.1 _ (hf.2 _ hz).1 _ ((rel _ _ hy hz).mp d)
      _ ((rel _ _ hx hy).mp e))

theorem Greedy.agreement (w : M.WellOrder A r)
    (tr : ∀ x y z, M.mem x A → M.mem y A → M.mem z A →
      M.atPair r x y → M.atPair r y z → M.atPair r x z)
    (a : M.Greedy A r c u) (b : M.Greedy A r c v) {x y}
    (hx : M.mem x u) (hy : M.mem y v) (lt : M.atPair r x y) : M.mem x v := by
  apply Classical.byContradiction
  intro no
  obtain ⟨B,hB⟩ := M.cut A (push u (push v (push r (M.env x))))
    (fun s => ((M.mem (s 0) (s 1) ∧ ¬M.mem (s 0) (s 2)) ∨
      (M.mem (s 0) (s 2) ∧ ¬M.mem (s 0) (s 1))) ∧
      (s 0 = s 4 ∨ M.atPair (s 3) (s 0) (s 4))) (by sets16410)
  change ∀ z, M.mem z B ↔ M.mem z A ∧
    ((M.mem z u ∧ ¬M.mem z v) ∨ (M.mem z v ∧ ¬M.mem z u)) ∧
    (z = x ∨ M.atPair r z x) at hB
  obtain ⟨z,hz,min⟩ := w.least B (fun _ h => ((hB _).mp h).1)
    ⟨x,(hB x).mpr ⟨a.1 _ hx,.inl ⟨hx,no⟩,.inl rfl⟩⟩
  obtain ⟨za,diff,le⟩ := (hB _).mp hz
  have prior (t) (ta : M.mem t A) (e : M.atPair r t z) : M.mem t u ↔ M.mem t v := by
    have tx : M.atPair r t x :=
      le.elim (fun p => p ▸ e) (tr _ _ _ ta za (a.1 _ hx) e)
    exact ⟨fun h => Classical.byContradiction fun n =>
      min t ((hB _).mpr ⟨ta,.inl ⟨h,n⟩,.inr tx⟩) e,
      fun h => Classical.byContradiction fun n =>
      min t ((hB _).mpr ⟨ta,.inr ⟨h,n⟩,.inr tx⟩) e⟩
  rcases diff with ⟨p,q⟩|⟨p,q⟩
  · have zy : M.atPair r z y :=
      le.elim (fun e => e.symm ▸ lt) fun e => tr _ _ _ za (a.1 _ hx) (b.1 _ hy) e lt
    rcases b.2.2 y z hy za zy with e|⟨t,ht,tp,tc⟩
    · exact q e
    exact w.irr z za ((a.2.1 _ _ ((prior t (b.1 _ ht) tp).mpr ht) p tc) ▸ tp)
  · rcases le with e|e
    · exact q (e.symm ▸ hx)
    rcases a.2.2 x z hx za e with m|⟨t,ht,tp,tc⟩
    · exact q m
    exact w.irr z za ((b.2.1 _ _ ((prior t (a.1 _ ht) tp).mp ht) p tc) ▸ tp)


theorem independent (A c : M.obj)
    (refl : ∀ x, M.mem x A → M.atPair c x x)
    (sym : ∀ x y, M.mem x A → M.mem y A → M.atPair c x y → M.atPair c y x) :
    ∃ U, M.sub U A ∧ (∀ x y, M.mem x U → M.mem y U → M.atPair c x y → x = y) ∧
      ∀ y, M.mem y A → ∃ x, M.mem x U ∧ M.atPair c x y := by
  obtain ⟨R,w,t⟩ := M.wellorder A
  obtain ⟨U,hU⟩ := M.cut A (push A (push R (M.env c)))
    (fun s => ∃ d, M.Greedy (s 1) (s 2) (s 3) d ∧ M.mem (s 0) d)
    (by apply D.some; apply D.both; apply D.greedy; apply D.atom)
  change ∀ x, M.mem x U ↔ M.mem x A ∧ ∃ d, M.Greedy A R c d ∧ M.mem x d at hU
  have sub : M.sub U A := fun _ h => ((hU _).mp h).1
  have add {d x} (g : M.Greedy A R c d) (h : M.mem x d) : M.mem x U :=
    (hU _).mpr ⟨g.1 _ h,_,g,h⟩
  have good : M.Greedy A R c U := by
    refine ⟨sub,?_,?_⟩
    · intro x y hx hy e
      obtain ⟨a,_,g,u⟩ := (hU _).mp hx
      obtain ⟨b,_,h,v⟩ := (hU _).mp hy
      rcases w.trich _ _ a b with l|l|l
      · exact l
      · exact h.2.1 x y (g.agreement w t h u v l) v e
      · exact g.2.1 x y u (h.agreement w t g v u l) e
    · intro x y hx hy lt
      obtain ⟨_,_,g,u⟩ := (hU _).mp hx
      rcases g.2.2 x y u hy lt with e|⟨z,hz,p,q⟩
      · exact .inl (add g e)
      · exact .inr ⟨z,add g hz,p,q⟩
  let hit (y : M.obj) := M.mem y U ∨ ∃ z, M.mem z U ∧ M.atPair R z y ∧ M.atPair c z y
  obtain ⟨B,hB⟩ := M.cut A (push U (push R (M.env c)))
    (fun s => ¬(M.mem (s 0) (s 1) ∨ ∃ z, M.mem z (s 1) ∧
      M.atPair (s 2) z (s 0) ∧ M.atPair (s 3) z (s 0))) (by sets16410)
  change ∀ x, M.mem x B ↔ M.mem x A ∧ ¬hit x at hB
  refine ⟨_,sub,good.2.1,?_⟩
  intro a ha
  by_cases p : hit a
  · rcases p with h|⟨z,h,_,q⟩
    · exact ⟨_,h,refl _ ha⟩
    · exact ⟨_,h,q⟩
  obtain ⟨x,hx,min⟩ := w.least B (fun _ h => ((hB _).mp h).1)
    ⟨a,(hB _).mpr ⟨ha,p⟩⟩
  obtain ⟨xa,n⟩ := (hB x).mp hx
  have block (y) (hy : M.mem y U) (e : M.atPair c y x) : False := by
    rcases w.trich _ _ (sub _ hy) xa with q|q|q
    · exact n (.inl (q ▸ hy))
    · exact n (.inr ⟨y,hy,q,e⟩)
    · exact n (good.2.2 y x hy xa q)
  have introU (y) (hy : M.mem y U) := (M.adjoin_iff U x y).mpr (.inl hy)
  have extend : M.Greedy A R c (M.adjoin U x) := by
    refine ⟨fun y hy => ((M.adjoin_iff _ _ _).mp hy).elim (sub y) (fun e => e.symm ▸ xa),?_,?_⟩
    · intro y z hy hz e
      rcases (M.adjoin_iff _ _ _).mp hy with b|b <;> rcases (M.adjoin_iff _ _ _).mp hz with d|d
      · exact good.2.1 _ _ b d e
      · exact (block y b (d ▸ e)).elim
      · exact (block z d (sym _ _ xa (sub z d) (b ▸ e))).elim
      · exact b.trans d.symm
    · intro y z hy hz lt
      have q : hit z := by
        rcases (M.adjoin_iff _ _ _).mp hy with e|e
        · exact good.2.2 _ _ e hz lt
        · exact Classical.byContradiction fun u => min z ((hB _).mpr ⟨hz,u⟩) (e ▸ lt)
      rcases q with u|⟨v,hv,l,b⟩
      · exact .inl (introU _ u)
      · exact .inr ⟨_,introU _ hv,l,b⟩
  exact (n (.inl (add extend ((M.adjoin_iff _ _ _).mpr (.inr rfl))))).elim

end IU16410.ZFCModel
