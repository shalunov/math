import RelayScalarTwoSourceAtomicNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

theorem actual_scalar_two_source_copy_from_quotients
    {κ η H J Y Y' p q D A F S T T' f f' : M.obj}
    (h : Inaccessible M κ) (v : levels M κ H)
    (h' : Inaccessible M η) (v' : levels M η J)
    (pre : Elementary M (M.app H κ) (M.app J η) p)
    (issuer : Elementary M Y Y' q) (yt : M.isTrans Y)
    (fix : ∀ n, M.mem n M.omega → M.app p n = n)
    (dx : M.mem D (M.app H κ)) (ax : M.mem A (M.app H κ)) (sx : M.mem S (M.app H κ))
    (dy : M.mem (M.power D) Y) (fy : M.mem F Y)
    (agree : ∀ R, M.sub R D → M.app p R = M.app q R)
    (I : ExactSeedQuotient M D F A S T f)
    (I' : ExactSeedQuotient M (M.app p D) (M.app q F) (M.app p A) (M.app p S) T' f')
    (uf : SeedUltra M D F) (uf' : SeedUltra M (M.app p D) (M.app q F))
    (a0 : ∃ a, M.mem a A) :
    ∃ k, Elementary M T T' k ∧
      ∀ g, M.mem g S → M.app k (M.app f g) = M.app f' (M.app p g) := by
  have tx := v.trans h.1.1 (at_top _ _)
  have tx' := v'.trans h'.1.1 (at_top _ _)
  have image g (gg : M.mem g S) : M.mem (M.app p g) (M.app p S) :=
    (pre.mem_iff (tx _ sx _ gg) sx).mpr gg
  have atomEq g h' (gg : M.mem g S) (hh : M.mem h' S) :
      M.app f g = M.app f h' ↔ M.app f' (M.app p g) = M.app f' (M.app p h') := by
    have step := scalar_two_source_mod_test h v pre tx' issuer yt dx ax dy fy (tx _ sx _ gg) (tx _ sx _ hh)
      ((I.stock _).mp gg) ((I.stock _).mp hh) agree true
    exact (I.atomic _ _ true gg hh).trans (step.trans (I'.atomic _ _ true (image _ gg) (image _ hh)).symm)
  obtain ⟨k,r⟩ := M.relate T T' (push S (push f (push p (M.env f'))))
    (fun z => ∃ g g', M.mem g (z 2) ∧ M.atPair (z 3) g (z 0) ∧
      M.atPair (z 4) g g' ∧ M.atPair (z 5) g' (z 1)) (by sets16410)
  change M.Rel T T' k (fun x y => ∃ g g', M.mem g S ∧ M.atPair f g x ∧
    M.atPair p g g' ∧ M.atPair f' g' y) at r
  obtain ⟨km,kr⟩ := r.map (by
    intro x xx
    obtain ⟨g,gg,gx⟩ := I.onto _ xx
    have gy := image _ gg
    refine ⟨_,(I'.map.2 _ gy).1,⟨g,_,gg,gx ▸ (I.map.2 _ gg).2,
      (pre.1.2 _ (tx _ sx _ gg)).2,(I'.map.2 _ gy).2⟩,?_⟩
    rintro y _ ⟨a,b,aa,ax,ab,by'⟩
    rw [← map_at pre.1 ab] at by'
    exact (map_at I'.map by').symm.trans
      ((atomEq _ _ aa gg).mp ((map_at I.map ax).trans gx.symm)))
  have read g (gg : M.mem g S) : M.app k (M.app f g) = M.app f' (M.app p g) :=
    map_at km ((r.2 _ _ (I.map.2 _ gg).1 (I'.map.2 _ (image _ gg)).1).mpr
      ⟨g,_,gg,(I.map.2 _ gg).2,(pre.1.2 _ (tx _ sx _ gg)).2,(I'.map.2 _ (image _ gg)).2⟩)
  have ki : M.InjOn k T := by
    intro x y xx yy eq
    obtain ⟨a,aa,rfl⟩ := I.onto _ xx
    obtain ⟨b,bb,rfl⟩ := I.onto _ yy
    rw [read _ aa,read _ bb] at eq
    exact (atomEq _ _ aa bb).mpr eq
  exact ⟨k,original_scalar_two_source_elementary_copy h v h' v' pre issuer yt fix dx ax sx dy fy agree
    I I' uf uf' a0 km ki read,read⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
