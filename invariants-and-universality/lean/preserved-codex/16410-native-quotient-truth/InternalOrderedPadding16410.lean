import InternalFiniteFoldLaw16410

/-! Inserting unit letters anywhere in an actual internally finite
ordered word preserves its product. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000

namespace IU16410.CentralPool.FiniteAxes
open ZFCModel
open SINMetric (WordValue WordScan)
open Heisenberg (unitR)
variable {M : ZFCModel.{0}}

private def PrefixMatch (M : ZFCModel.{0}) (j m s k : M.obj) : Prop :=
  ∀ i v, M.mem i m → M.atPair j i v → (M.mem i s ↔ M.mem v k)

private theorem dPrefixMatch (M : ZFCModel.{0}) (j m s k : Nat) :
    M.D (fun E => PrefixMatch M (E j) (E m) (E s) (E k)) := by
  unfold PrefixMatch
  sets16410

private theorem prefix_sub {s m : M.obj} (hm : M.mem m M.omega)
    (hs : M.mem s (M.succ m)) : M.sub s m := by
  rcases (M.mem_succ _ _).mp hs with lt|e
  · exact M.omega_ord.2.1 _ hm _ lt
  · exact fun _ h => e ▸ h

private theorem succ_loc {k n : M.obj} (hn : M.mem n M.omega)
    (hi : M.mem (M.succ k) (M.succ n)) : M.mem k n := by
  rcases (M.mem_succ _ _).mp hi with a|e
  · exact M.omega_ord.2.1 _ hn _ a _ ((M.mem_succ k k).mpr (.inr rfl))
  · exact e ▸ ((M.mem_succ k k).mpr (.inr rfl))

private theorem left_of_right {k a : M.obj} (hk : M.mem k M.omega)
    (h : M.mem k a) (q : M.mem a k) : False :=
  not_self M _ (M.omega_ord.2.1 _ hk _ q _ h)

/-- The same model's ordinal-indexed word may be padded by units at
arbitrary positions without changing its product. No commutativity
or externally standard finite length is needed. -/
theorem ordered_padding_product (G : GroupCode M) {m n j l v a b : M.obj}
    (hm : M.mem m M.omega) (hn : M.mem n M.omega)
    (J : M.Map j m n) (_L : M.Map l m G.carrier) (_V : M.Map v n G.carrier)
    (mono : ∀ i k, M.mem i m → M.mem k m → M.mem i k → M.mem (M.app j i) (M.app j k))
    (letters : ∀ i, M.mem i m → M.app v (M.app j i) = M.app l i)
    (zeros : ∀ k, M.mem k n → (¬∃ i, M.atPair j i k) → M.app v k = G.id)
    (old : WordValue G l m a) (new : WordValue G v n b) : a = b := by
  obtain ⟨p,P,pa⟩ := old
  obtain ⟨q,Q,qb⟩ := new
  let Good k := ∀ s x y, M.mem s (M.succ m) → PrefixMatch M j m s k →
    M.atPair p s x → M.atPair q k y → x = y
  have all : ∀ k, M.mem k M.omega → Good k := by
    refine M.induct (push j (push m (push (M.succ m) (push p (M.env q)))))
      (fun E => ∀ s x y, M.mem s (E 3) → PrefixMatch M (E 1) (E 2) s (E 0) →
        M.atPair (E 4) s x → M.atPair (E 5) (E 0) y → x = y)
      (by repeat first | apply dPrefixMatch | apply D.every | apply D.imp | apply D.atPair | apply D.atom | apply D.equal)
      ?_ ?_
    · change Good M.empty
      intro s x y hs match0 px qy
      have se : s = M.empty := by
        apply Classical.byContradiction
        intro ne
        have zo : M.mem M.empty M.omega := M.laws.infinity.1.1
        have so := M.omega_ord.1 _ (M.laws.infinity.1.2 _ hm) _ hs
        have zs : M.mem M.empty s := by
          rcases M.omega_ord.2.2 _ _ zo so with e|e|e
          · exact (ne e.symm).elim
          · exact e
          · exact (M.laws.empty_spec _ e).elim
        have zm := prefix_sub hm hs _ zs
        exact M.laws.empty_spec _ ((match0 _ _ zm (J.2 _ zm).2).mp zs)
      subst s
      exact (map_at P.map px).symm.trans (P.start.trans (Q.start.symm.trans (map_at Q.map qy)))
    · intro k hk ih
      change Good k at ih
      change Good (M.succ k)
      intro s x y hs mt px qy
      have kn := succ_loc hn (pair_domain Q.map qy).1
      have qk := (Q.map.2 k ((M.mem_succ n k).mpr (.inl kn))).2
      have pS := (P.map.2 _ hs).2
      by_cases hit : ∃ i, M.atPair j i k
      · obtain ⟨i,ji⟩ := hit
        have im := (pair_domain J ji).1
        have iw := M.omega_ord.1 _ hm _ im
        have ik : M.app j i = k := map_at J ji
        have before (t u) (tm : M.mem t m) (tu : M.atPair j t u) :
            M.mem t i ↔ M.mem u k := by
          have te : M.app j t = u := map_at J tu
          refine ⟨fun ti => te ▸ (ik ▸ mono t i tm im ti),?_⟩
          intro uk
          rcases M.omega_ord.2.2 _ _ (M.omega_ord.1 _ hm _ tm) iw with e|e|e
          · subst t
            exact (not_self M _ (((map_at J ji).symm.trans (map_at J tu)) ▸ uk)).elim
          · exact e
          · exact (left_of_right hk (te ▸ (ik ▸ mono i t im tm e)) uk).elim
        have equal (t u) (tm : M.mem t m) (tu : M.atPair j t u) :
            t = i ↔ u = k := by
          refine ⟨fun h => (map_at J tu).symm.trans (h ▸ ik),?_⟩
          intro eq
          subst u
          rcases M.omega_ord.2.2 _ _ (M.omega_ord.1 _ hm _ tm) iw with e|e|e
          · exact e
          · exact (not_self M _ ((before t k tm tu).mp e)).elim
          · exact (not_self M _ ((map_at J tu) ▸ (ik ▸ mono i t im tm e))).elim
        have se : s = M.succ i := by
          apply M.laws.ext
          intro t
          constructor
          · intro ts
            have tm := prefix_sub hm hs t ts
            have tu := (J.2 _ tm).2
            rcases (M.mem_succ _ _).mp ((mt _ _ tm tu).mp ts) with a|e
            · exact (M.mem_succ _ _).mpr (.inl ((before _ _ tm tu).mpr a))
            · exact (M.mem_succ _ _).mpr (.inr ((equal _ _ tm tu).mpr e))
          · intro ti
            have tm : M.mem t m := ((M.mem_succ _ _).mp ti).elim
              (fun lt => M.omega_ord.2.1 _ hm _ im _ lt) (fun eq => eq.symm ▸ im)
            have tu := (J.2 _ tm).2
            apply (mt _ _ tm tu).mpr
            apply (M.mem_succ _ _).mpr
            exact ((M.mem_succ _ _).mp ti).elim
              (fun lt => .inl ((before _ _ tm tu).mp lt))
              (fun eq => .inr ((equal _ _ tm tu).mp eq))
        subst s
        have ii := (M.mem_succ m i).mpr (.inl im)
        have pp := ih _ _ _ ii before (P.map.2 _ ii).2 qk
        have ll : M.app v k = M.app l i := ik ▸ letters i im
        rw [← map_at P.map px,← map_at Q.map qy,P.step i im,Q.step k kn,pp,ll]
      · have same : PrefixMatch M j m s k := by
          intro i u hi ju
          refine ⟨fun z => ?_,fun z => (mt _ _ hi ju).mpr ((M.mem_succ k u).mpr (.inl z))⟩
          rcases (M.mem_succ _ _).mp ((mt _ _ hi ju).mp z) with z|e
          · exact z
          · exact (hit ⟨i,e ▸ ju⟩).elim
        have pp := ih _ _ _ hs same pS qk
        rw [← map_at P.map px,← map_at Q.map qy,Q.step k kn,zeros k kn hit,← pp,unitR G (P.map.2 _ hs).1]
  exact all n hn m a b ((M.mem_succ _ _).mpr (.inr rfl))
    (fun _ _ hi hj => ⟨fun _ => (pair_domain J hj).2,fun _ => hi⟩) pa qb

end IU16410.CentralPool.FiniteAxes

#print axioms IU16410.CentralPool.FiniteAxes.ordered_padding_product
