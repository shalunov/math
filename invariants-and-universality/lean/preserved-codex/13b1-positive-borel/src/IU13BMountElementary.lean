import IU13BMountTV
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {Q P H J D E K U V n i s t A B : M.obj}

theorem elementary_from_witnesses (m : M.Map J Q P) (inj : M.InjOn J Q)
    (read : ∀ x y, M.mem x Q → M.mem y Q → (M.mem (M.app J x) (M.app J y) ↔ M.mem x y))
    (r : RangeOf M J Q H) (w : Witnesses M P H) :
    Elementary M Q P J := by
  refine ⟨m,inj,?_⟩
  intro n nw U V u v D E gen s t su tv fit
  obtain ⟨K,k,l⟩ := actual_least_closed_family v v
  obtain ⟨L,e⟩ := matching_graph m u v K
  have atoms (b : Prop) (i j) (ni : M.mem i n) (nj : M.mem j n) (R S)
      (c : atom M U R i j b) (d : atom M V S i j b) : Matched M n J U V R S := by
    refine ⟨fun _ a => ((c _).mp a).1,fun _ a => ((d _).mp a).1,?_⟩
    intro x y xu yv coord
    have a := ((u _).mp xu).2 _ ni
    have z := ((u _).mp xu).2 _ nj
    have eq : M.app J (M.app x i) = M.app J (M.app x j) ↔ M.app x i = M.app x j :=
      ⟨inj _ _ a.1 z.1,congrArg (M.app J)⟩
    rw [c,d,coord _ ni,coord _ nj,eq,read _ _ a.1 z.1,and_iff_right xu,and_iff_right yv]
  have closed : Closed M n Q P U V L := by
    constructor
    · intro i j ni nj R S g
      apply (e _ _).mpr
      rcases g with ⟨c,d⟩|⟨c,d⟩
      · exact ⟨k.atoms i j ni nj _ _ (.inl ⟨d,d⟩),atoms _ _ _ ni nj _ _ c d⟩
      exact ⟨k.atoms i j ni nj _ _ (.inr ⟨d,d⟩),atoms _ _ _ ni nj _ _ c d⟩
    · intro R S rs A B a b
      obtain ⟨z,x⟩ := (e _ _).mp rs
      refine (e _ _).mpr ⟨k.neg _ _ z _ _ b b,fun _ h => ((a _).mp h).1,
        fun _ h => ((b _).mp h).1,?_⟩
      intro y f yu fv q
      rw [a,b,x.2.2 y f yu fv q,and_iff_right yu,and_iff_right fv]
    · intro R S A B rs ab C W c d
      obtain ⟨i,x⟩ := (e _ _).mp rs
      obtain ⟨j,y⟩ := (e _ _).mp ab
      refine (e _ _).mpr ⟨k.conj _ _ _ _ i j _ _ d d,fun _ h => x.1 _ ((c _).mp h).1,
        fun _ h => x.2.1 _ ((d _).mp h).1,?_⟩
      intro g f gu fv z
      rw [c,d,x.2.2 g f gu fv z,y.2.2 g f gu fv z]
    intro i ni R S rs A B a b
    obtain ⟨i',x⟩ := (e _ _).mp rs
    exact (e _ _).mpr ⟨k.some _ ni _ _ i' _ _ b b,x.project m r u v w nw ni ((l _ _).mp i') a b⟩
  exact ((e _ _).mp (gen L closed)).2.2.2 _ _ su tv fit
end IU13B1.Neeman
