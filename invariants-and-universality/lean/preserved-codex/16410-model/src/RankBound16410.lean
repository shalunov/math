import InternalOrder16410

/-! Bound a well-order by an internal ordinal if all proper initial
segments are too small to admit an injection from that ordinal. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {A k r : M.obj}

def adjoin (M : ZFCModel.{u}) (a x : M.obj) := M.sUnion (M.pair a (M.singleton x))

theorem adjoin_iff (M : ZFCModel.{u}) (a x y : M.obj) :
    M.mem y (M.adjoin a x) ↔ M.mem y a ∨ y = x := by
  rw [adjoin,M.laws.union_spec]
  constructor
  · rintro ⟨b,h,e⟩
    rcases (M.laws.pair_spec _ _ _).mp h with t|t <;> subst b
    · exact .inl e
    · exact .inr (((M.laws.pair_spec _ _ _).mp e).elim id id)
  · rintro (h|h)
    · exact ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),h⟩
    · exact ⟨_,(M.laws.pair_spec _ _ _).mpr (.inr rfl),(M.laws.pair_spec _ _ _).mpr (.inl h)⟩

theorem wellOrder_bound (w : M.WellOrder A r) (ok : M.Ordinal k)
    (small : ∀ x, M.mem x A → ∀ B, M.sub B A →
      (∀ y, M.mem y B → M.atPair r y x) → ¬M.AtMost k B) : M.AtMost A k := by
  obtain ⟨d,g,h,maximal⟩ := largest_labels w ok
  suffices sub : M.sub A d from trans (sub_bound sub) ⟨g,h.2.1,h.inj w⟩
  intro a ha
  apply Classical.byContradiction
  intro no
  obtain ⟨B,hB⟩ := M.cut A (M.env d) (fun s => ¬M.mem (s 0) (s 1)) (by sets16410)
  obtain ⟨x,hx,min⟩ := w.least B (fun _ p => ((hB _).mp p).1)
    ⟨a,(hB _).mpr ⟨ha,no⟩⟩
  obtain ⟨xa,xd⟩ := (hB x).mp hx
  change ¬M.mem x d at xd
  have before (y) (hy : M.mem y A) (lt : M.atPair r y x) : M.mem y d :=
    Classical.byContradiction fun n => min y ((hB y).mpr ⟨hy,n⟩) lt
  obtain ⟨unused,hu⟩ := M.cut k (push r (push x (M.env g)))
    (fun s => ¬∃ y, M.atPair (s 1) y (s 2) ∧ M.atPair (s 3) y (s 0)) (by sets16410)
  change ∀ i, M.mem i unused ↔ M.mem i k ∧ ¬∃ y, M.atPair r y x ∧ M.atPair g y i at hu
  have ne : unused ≠ M.empty := by
    intro emp
    obtain ⟨C,hC⟩ := M.cut d (push r (M.env x))
      (fun s => M.atPair (s 1) (s 0) (s 2)) (by sets16410)
    apply small x xa C (fun _ t => h.1 _ ((hC _).mp t).1) (fun _ t => ((hC _).mp t).2)
    obtain ⟨R,hR⟩ := M.relate k C (M.env g)
      (fun s => M.atPair (s 2) (s 1) (s 0)) (by sets16410)
    apply disjoint_codes hR
    · intro i hi
      have used : ∃ y, M.atPair r y x ∧ M.atPair g y i :=
        Classical.byContradiction fun n => nonempty_set ((hu i).mpr ⟨hi,n⟩) emp
      obtain ⟨y,p,q⟩ := used
      exact ⟨y,(hC _).mpr ⟨(pair_domain h.2.1 q).1,p⟩,q⟩
    · intro i j y _ _ _ p q
      exact (map_at h.2.1 p).symm.trans (map_at h.2.1 q)
  obtain ⟨i,hi,least⟩ := M.laws.foundation _ ne
  obtain ⟨ik,fresh⟩ := (hu i).mp hi
  let t := M.adjoin d x
  have add := M.adjoin_iff d x
  change ∀ y, M.mem y t ↔ M.mem y d ∨ y = x at add
  have sub : M.sub t A := by
    intro y hy
    exact ((add _).mp hy).elim (h.1 y) fun e => e.symm ▸ xa
  obtain ⟨R,hR⟩ := M.relate t k (push g (push x (M.env i)))
    (fun s => M.atPair (s 2) (s 0) (s 1) ∨ (s 0 = s 3 ∧ s 1 = s 4)) (by sets16410)
  change M.Rel t k R (fun y j => M.atPair g y j ∨ (y = x ∧ j = i)) at hR
  obtain ⟨map,_⟩ := hR.map (fun y hy => by
    rcases (add _).mp hy with u|u
    · obtain ⟨p,q⟩ := h.2.1.2 y u
      refine ⟨_,p,.inl q,?_⟩
      rintro j _ (e|⟨rfl,_⟩)
      · exact (map_at h.2.1 e).symm
      · exact (xd u).elim
    · subst y
      refine ⟨i,ik,.inr ⟨rfl,rfl⟩,?_⟩
      rintro j _ (e|e)
      · exact (xd (pair_domain h.2.1 e).1).elim
      · exact e.2)
  have old {y j} (p : M.atPair g y j) : M.atPair R y j := by
    obtain ⟨v,u⟩ := pair_domain h.2.1 p
    exact (hR.2 _ _ ((add _).mpr (.inl v)) u).mpr (.inl p)
  have restrict {y j} (hy : M.mem y d) (p : M.atPair R y j) : M.atPair g y j := by
    have e := (map_at map (old (h.2.1.2 _ hy).2)).symm.trans (map_at map p)
    exact e ▸ (h.2.1.2 _ hy).2
  apply xd
  refine maximal t R ⟨sub,map,?_⟩ x ((add _).mpr (.inr rfl))
  intro y j p
  obtain ⟨v,l⟩ := pair_domain map p
  rcases (hR.2 y j v l).mp p with q|⟨rfl,rfl⟩
  · constructor
    · intro z hz lt
      obtain ⟨u,n⟩ := (h.2.2 _ _ q).1 _ hz lt
      exact ⟨(add _).mpr (.inl u),fun a => n (restrict u a)⟩
    · intro m hm
      obtain ⟨z,lt,gz⟩ := (h.2.2 _ _ q).2 _ hm
      exact ⟨_,lt,old gz⟩
  · constructor
    · intro z hz lt
      have u := before z hz lt
      exact ⟨(add _).mpr (.inl u),fun e => fresh ⟨z,lt,restrict u e⟩⟩
    · intro m hm
      have used : ∃ z, M.atPair r z y ∧ M.atPair g z m :=
        Classical.byContradiction fun n => least _ hm ((hu _).mpr ⟨ok.1 _ ik _ hm,n⟩)
      obtain ⟨z,lt,gz⟩ := used
      exact ⟨_,lt,old gz⟩

end IU16410.ZFCModel
