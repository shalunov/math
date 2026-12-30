import IU13BNativeRule5DeriveTest

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}


def DerivedPartial (V : ZFCModel.{0}) (τ A f : V.obj) :=
  ∃ D, V.sub D τ ∧ V.Map f D A

/-- Membership in the scoped representative set is exact for the
same j. An arbitrary coded witness has a bounded graph because its
domain is a subset of τ and its range lies inside A. -/
theorem derive_representative_iff
    {δ H Ambient X Y j τ α W N L Wr I E U A p : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H)
    (tr : V.isTrans Ambient) (incl : V.sub (V.app H δ) Ambient)
    (td : V.mem τ δ) (ha : Inaccessible V α) (wa : levels V α W)
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (inc : V.sub (V.app H δ) X) (low : V.sub α (V.app j τ))
    (load : V.sub (V.app W α) Y)
    (ns : SupportStock V V.one τ (V.app N V.one))
    (ls : SupportStock V V.one α (V.app L V.one))
    (er : V.mem E (V.app H δ)) (tower : ActualDerivedTower V N L j I E U)
    (nm : V.Map N V.omega Wr) (ar : V.mem A (V.app H δ)) :
    Scope.Representative V Ambient V.empty V.one τ A α E p ↔
      ∃ f a D, V.mem a α ∧ V.sub D τ ∧ V.Map f D A ∧ V.mem a (V.app j D) ∧
        p = V.ordered f a := by
  have w1 : V.mem V.one V.omega := V.laws.infinity.1.2 _ V.laws.infinity.1.1
  have hit {D a} (ds : V.sub D τ) (aa : V.mem a α) :=
    derive_seed_member_iff d h tr incl td ha wa e tx ty inc low load ns ls er tower
      (nm.2 _ w1).2 ds aa
  constructor
  · rintro ⟨f,_,a,aa,D,_,ds,m,test,eq⟩
    exact ⟨f,a,D,aa,ds,m,(hit ds aa).mp test,eq⟩
  · rintro ⟨f,a,D,aa,ds,m,aj,eq⟩
    have dr := rank_subset_mem h (h.ordinals d.1.1 (at_top _ _) _ td) ds
    exact ⟨f,incl _ (rank_map_mem d h dr ar m),a,aa,D,incl _ dr,ds,m,(hit ds aa).mpr aj,eq⟩

/-- Both comparison tests on partial representatives are read from
the same all-arity tower, including supports outside the range of j. -/
theorem derive_scoped_tests
    {δ H Ambient X Y j τ α W N L Wr I E U A f g a b : V.obj}
    (d : Inaccessible V δ) (h : levels V δ H)
    (tr : V.isTrans Ambient) (incl : V.sub (V.app H δ) Ambient)
    (td : V.mem τ δ) (ad : V.mem α δ) (ha : Inaccessible V α) (wa : levels V α W)
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (inc : V.sub (V.app H δ) X) (load : V.sub (V.app W α) Y)
    (ns : SupportStock V V.two τ (V.app N V.two))
    (ls : SupportStock V V.two α (V.app L V.two))
    (er : V.mem E (V.app H δ)) (tower : ActualDerivedTower V N L j I E U)
    (nr : V.mem N (V.app H δ)) (nm : V.Map N V.omega Wr)
    (ar : V.mem A (V.app H δ))
    (pf : DerivedPartial V τ A f) (pg : DerivedPartial V τ A g)
    (aa : V.mem a α) (ba : V.mem b α) :
    (Scope.Test V Ambient V.empty V.one V.two τ E (V.ordered f a) (V.ordered g b) ↔
      ∃ u v, V.atPair (V.app j f) a u ∧ V.atPair (V.app j g) b v ∧ u = v) ∧
    (Scope.TestMem V Ambient V.empty V.one V.two τ E (V.ordered f a) (V.ordered g b) ↔
      ∃ u v, V.atPair (V.app j f) a u ∧ V.atPair (V.app j g) b v ∧ V.mem u v) := by
  obtain ⟨D,ds,fm⟩ := pf
  obtain ⟨G,gs,gm⟩ := pg
  have kr := h.ordinals d.1.1 (at_top _ _) _ td
  have fr := rank_map_mem d h (rank_subset_mem h kr ds) ar fm
  have gr := rank_map_mem d h (rank_subset_mem h kr gs) ar gm
  have test eq := derive_test_iff eq d h tr incl ad ha wa e tx ty inc load ns ls er tower
    nr nm ds gs fm gm fr gr aa ba
  exact ⟨test true,test false⟩

end IU13B1.RankClock.Rule5
