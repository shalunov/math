import GroundPower16410

/-! Internal bounds for countable subsets and sequences with small range. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {X F S k : M.obj}

theorem sequence_mono (hk : M.CountablePower k) (le : M.AtMost X k)
    (hF : ∀ f, M.mem f F → M.Map f M.omega X) : M.AtMost F k := by
  obtain ⟨A,hA,e⟩ := hk
  obtain ⟨g,hg,j⟩ := le
  obtain ⟨R,hR⟩ := M.relate F A (M.env g)
    (fun s => ∀ i x y, M.atPair (s 0) i x → M.atPair (s 2) x y → M.atPair (s 1) i y)
    (by sets16410)
  change M.Rel F A R (fun f t => ∀ i x y, M.atPair f i x → M.atPair g x y → M.atPair t i y) at hR
  refine trans (disjoint_codes hR ?_ ?_) (small_of_equinum e)
  · intro f hf
    have a := hF _ hf
    obtain ⟨r,hr⟩ := M.relate M.omega k (push f (M.env g))
      (fun s => ∃ x, M.atPair (s 2) (s 0) x ∧ M.atPair (s 3) x (s 1)) (by sets16410)
    obtain ⟨t,ht,h⟩ := select hr (fun i hi =>
      ⟨_,(hg.2 _ (a.2 _ hi).1).1,_,(a.2 _ hi).2,(hg.2 _ (a.2 _ hi).1).2⟩)
    refine ⟨t,(hA _).mpr ht,?_⟩
    intro i x y p q
    have hi := (pair_domain a p).1
    obtain ⟨z,u,v⟩ := h _ hi
    have eq : x = z := (map_at a p).symm.trans (map_at a u)
    subst z
    have ey : M.app t i = y := (map_at hg v).symm.trans (map_at hg q)
    rw [← ey]
    exact (ht.2 _ hi).2
  · intro f b t hf hb ht p q
    have a := hF _ hf
    have c := hF _ hb
    have d := (hA t).mp ht
    apply M.map_ext a c
    intro i hi
    obtain ⟨u,v⟩ := a.2 i hi
    obtain ⟨l,m⟩ := c.2 i hi
    exact j _ _ u l ((map_at d (p _ _ _ v (hg.2 _ u).2)).symm.trans
      (map_at d (q _ _ _ m (hg.2 _ l).2)))

/-- A distinguished missing value k marks the unused positions. -/
theorem countable_family (hi : M.InfiniteCard k) (hk : M.CountablePower k)
    (le : M.AtMost X k) (hS : ∀ s, M.mem s S → M.sub s X ∧ M.AtMost s M.omega) :
    M.AtMost S k := by
  have sω : M.sub M.omega k := hi.2.elim
    (fun t => t.symm ▸ (show M.sub M.omega M.omega from fun _ h => h)) (hi.1.1.1 _)
  obtain ⟨g,hg,j⟩ := le
  obtain ⟨A,hA⟩ := M.map_space M.omega (M.succ k)
  obtain ⟨r,hr⟩ := M.relate S A (push X (M.env g))
    (fun s => ∀ x, M.mem x (s 2) → (M.mem x (s 0) ↔
      ∃ n y, M.atPair (s 3) x y ∧ M.atPair (s 1) n y)) (by sets16410)
  change M.Rel S A r (fun s f => ∀ x, M.mem x X → (M.mem x s ↔
    ∃ n y, M.atPair g x y ∧ M.atPair f n y)) at hr
  refine trans (disjoint_codes hr ?_ ?_) (sequence_mono hk (add_one sω) fun _ h => (hA _).mp h)
  · intro s hs
    obtain ⟨sub,d,hd,inj⟩ := hS s hs
    obtain ⟨R,hR⟩ := M.relate M.omega (M.succ k) (push d (push g (M.env k)))
      (fun t => (∃ x, M.atPair (t 2) x (t 0) ∧ M.atPair (t 3) x (t 1)) ∨
        ((¬∃ x, M.atPair (t 2) x (t 0)) ∧ t 1 = t 4)) (by sets16410)
    change M.Rel M.omega (M.succ k) R (fun n y =>
      (∃ x, M.atPair d x n ∧ M.atPair g x y) ∨ ((¬∃ x, M.atPair d x n) ∧ y = k)) at hR
    obtain ⟨f,hf,code⟩ := select hR fun n _ => by
      by_cases a : ∃ x, M.atPair d x n
      · obtain ⟨x,p⟩ := a
        obtain ⟨v,q⟩ := hg.2 _ (sub _ (pair_domain hd p).1)
        exact ⟨_,(M.mem_succ _ _).mpr (.inl v),.inl ⟨_,p,q⟩⟩
      · exact ⟨k,(M.mem_succ _ _).mpr (.inr rfl),.inr ⟨a,rfl⟩⟩
    refine ⟨f,(hA _).mpr hf,?_⟩
    intro x hx
    constructor
    · intro u
      obtain ⟨hn,p⟩ := hd.2 _ u
      rcases code _ hn with ⟨z,q,t⟩|⟨n,_⟩
      · have e := inj _ _ (pair_domain hd q).1 u (map_at hd q)
        subst z
        exact ⟨_,_,t,(hf.2 _ hn).2⟩
      · exact (n ⟨x,p⟩).elim
    · rintro ⟨n,y,t,p⟩
      have e := map_at hf p
      subst y
      rcases code _ (pair_domain hf p).1 with ⟨z,q,v⟩|⟨_,m⟩
      · have a := j _ _ (pair_domain hg v).1 hx ((map_at hg v).trans (map_at hg t).symm)
        exact a ▸ (pair_domain hd q).1
      · exact (not_self M k (m ▸ (pair_domain hg t).2)).elim
  · intro s u f hs hu _ p q
    exact M.laws.ext _ _ fun x =>
      ⟨fun h => ((p _ ((hS _ hs).1 _ h)).trans (q _ ((hS _ hs).1 _ h)).symm).mp h,
       fun h => ((q _ ((hS _ hu).1 _ h)).trans (p _ ((hS _ hu).1 _ h)).symm).mp h⟩

theorem onto_of_small (h : M.AtMost X k) (ne : ∃ x, M.mem x X) :
    ∃ g, M.Map g k X ∧ M.Onto g k X := by
  obtain ⟨f,hf,i⟩ := h
  obtain ⟨r,hr⟩ := M.relate k X (M.env f)
    (fun s => ∀ y, M.atPair (s 2) y (s 0) → s 1 = y) (by sets16410)
  change M.Rel k X r (fun j x => ∀ y, M.atPair f y j → x = y) at hr
  obtain ⟨g,hg,he⟩ := select hr fun j _ => by
    by_cases q : ∃ x, M.atPair f x j
    · obtain ⟨x,e⟩ := q
      have hx := (pair_domain hf e).1
      exact ⟨x,hx,fun y p => i _ _ hx (pair_domain hf p).1 ((map_at hf e).trans (map_at hf p).symm)⟩
    · obtain ⟨x,hx⟩ := ne
      exact ⟨x,hx,fun y p => (q ⟨y,p⟩).elim⟩
  exact ⟨g,hg,fun x hx => ⟨_,(hf.2 _ hx).1,he _ (hf.2 _ hx).1 x (hf.2 _ hx).2⟩⟩

end IU16410.ZFCModel
