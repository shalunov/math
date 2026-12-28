import RelayMultiSeedRosterNative
import RelayGStarAppendNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000

open IU16410 IU16410.ZFCModel IU13B1.Large

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

private def AmalgamThrough (V : ZFCModel.{0}) (i n A s t w : V.obj) :=
  ∃ k u q, V.mem k w ∧ SupportMap V u k A ∧ SupportMap V q i k ∧ V.sub n k ∧
    (∀ x a, V.mem x n → V.atPair s x a → V.atPair u x a) ∧
    ∀ x y a, V.mem x i → V.atPair q x y → V.atPair t x a → V.atPair u y a

/-- Genuine binary support amalgamation at internal natural lengths.
The new seed is an actual word, and both old words are obtained by
internally coded index maps. The induction occurs on the model's ω. -/
theorem internal_finite_seed_amalgam {n m A s t : V.obj}
    (nn : V.mem n V.omega) (mm : V.mem m V.omega)
    (sm : V.Map s n A) (tm : V.Map t m A) :
    ∃ k u p q, V.mem k V.omega ∧ V.Map u k A ∧ V.Map p n k ∧ V.Map q m k ∧
      ComposedGraph V p u s ∧ ComposedGraph V q u t := by
  have all : ∀ j, V.mem j V.omega →
      (∃ b, b = V.succ m ∧ V.mem j b) → AmalgamThrough V j n A s t V.omega := by
    refine V.induct (push m (push n (push A (push s (push t (V.env V.omega))))))
      (fun z => (∃ b, b = V.succ (z 1) ∧ V.mem (z 0) b) →
        AmalgamThrough V (z 0) (z 2) (z 3) (z 4) (z 5) (z 6))
      (by
        unfold AmalgamThrough SupportMap
        apply ZFCModel.D.imp
        · apply ZFCModel.D.some
          apply ZFCModel.D.both
          · apply ZFCModel.D.succEq
          · sets16410
        · sets16410) ?_ ?_
    · intro _
      have emptyMap : V.Map V.empty V.empty n :=
        ⟨fun w h => (V.laws.empty_spec _ h).elim,fun w h => (V.laws.empty_spec _ h).elim⟩
      exact ⟨n,s,V.empty,nn,supportMap_iff.mpr sm,supportMap_iff.mpr emptyMap,fun _ x => x,
        fun _ _ _ a => a,fun _ _ _ h => (V.laws.empty_spec _ h).elim⟩
    · intro j jj ih jm
      change (∃ b, b = V.succ m ∧ V.mem (V.succ j) b) at jm
      obtain ⟨_,rfl,jm⟩ := jm
      have jm' : V.mem j m :=
        ((V.mem_succ _ _).mp jm).elim
          (fun j' => (ord_mem V.omega_ord mm).1 _ j' _ (at_top _ _))
          (fun j' => j' ▸ at_top V j)
      obtain ⟨k,u,q,kk,us,qs,sub,keep,rkeep⟩ := ih ⟨_,rfl,(V.mem_succ _ _).mpr (.inl jm')⟩
      have um := supportMap_iff.mp us
      have qm := supportMap_iff.mp qs
      have tw := tm.2 _ jm'
      obtain ⟨u',mu',new,old⟩ := gstar_append um tw.1
      have wider : V.Map q j (V.succ k) :=
        ⟨qm.1,fun x hx => ⟨(V.mem_succ _ _).mpr (.inl (qm.2 _ hx).1),(qm.2 _ hx).2⟩⟩
      obtain ⟨q',mq',qnew,qold⟩ := gstar_append wider (at_top V k)
      refine ⟨V.succ k,u',q',V.laws.infinity.1.2 _ kk,supportMap_iff.mpr mu',
        supportMap_iff.mpr mq',fun x xj => below_top (sub _ xj),?_,?_⟩
      · intro x a xn xa
        have xk := sub _ xn
        have q := map_at um (keep _ _ xn xa)
        exact ((old _ xk).trans q).symm ▸ (mu'.2 _ (below_top xk)).2
      · intro x y a hx qy ta
        rcases (V.mem_succ _ _).mp hx with lx|rfl
        · have eq := (map_at mq' qy).symm.trans (qold _ lx)
          subst y
          have q := map_at um (rkeep _ _ _ lx (qm.2 _ lx).2 ta)
          have yk := (qm.2 _ lx).1
          exact ((old _ yk).trans q).symm ▸ (mu'.2 _ (below_top yk)).2
        · have eq := (map_at mq' qy).symm.trans qnew
          subst y
          have aeq := map_at tm ta
          exact (new.trans aeq).symm ▸ (mu'.2 _ (at_top _ _)).2
  obtain ⟨k,u,q,kk,us,qs,sub,keep,rkeep⟩  := all m mm ⟨_,rfl,at_top _ _⟩
  have um := supportMap_iff.mp us
  have qm := supportMap_iff.mp qs
  obtain ⟨p,r⟩ := V.relate n k (V.env n) (fun z => z 0 = z 1) (by sets16410)
  change V.Rel n k p (fun x y => x = y) at r
  obtain ⟨mp,_⟩ := r.map (fun x xn => ⟨x,sub _ xn,rfl,fun y _ eq => eq.symm⟩)
  refine ⟨k,u,p,q,kk,um,mp,qm,?_,?_⟩
  · intro x a
    constructor
    · intro p'
      have xn := (pair_domain sm p').1
      exact ⟨x,(r.2 _ _ xn (sub _ xn)).mpr rfl,keep _ _ xn p'⟩
    · rintro ⟨y,px,uy⟩
      have xn := (pair_domain mp px).1
      have yk := (pair_domain mp px).2
      have eq := (r.2 _ _ xn yk).mp px
      subst y
      have ue := map_at um uy
      have same := map_at um (keep _ _ xn (sm.2 _ xn).2)
      exact (ue.symm.trans same).symm ▸ (sm.2 _ xn).2
  · intro x a
    constructor
    · intro t'
      have xm := (pair_domain tm t').1
      exact ⟨_,(qm.2 _ xm).2,rkeep _ _ _ xm (qm.2 _ xm).2 t'⟩
    · rintro ⟨y,qx,uy⟩
      have xm := (pair_domain qm qx).1
      have ue := map_at um uy
      have same := map_at um (rkeep _ _ _ xm qx (tm.2 _ xm).2)
      exact (ue.symm.trans same).symm ▸ (tm.2 _ xm).2

end IU13B2.Dyadic.InternalTree.Loom
