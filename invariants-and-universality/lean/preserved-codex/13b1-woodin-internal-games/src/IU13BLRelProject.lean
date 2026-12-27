import IU13BLRelOps

/-! Conjoin the membership guard before existential projection. -/
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {n X Y U V F H J A B D E R S i j s t a u v : M.obj}

theorem Region.projected (d : Region M n A U F D B) (u : codes M n A U)
    (f : codes M (M.succ n) X F) (tx : M.isTrans X) (ma : M.mem A X) (hi : M.mem i n)
    (r : project M n A D i R) (g : atom M F E i n False)
    (e : meet M B E V) (q : project M (M.succ n) X V i S) :
    Region M n A U F R S := by
  have ne : n ≠ i := fun h => not_self M _ (h ▸ hi)
  have guard (t) : M.mem t E ↔ M.mem t F ∧ M.mem (M.app t i) (M.app t n) := by
    rw [g]
    simp
  refine ⟨fun s h => ?_,fun t h => ?_,?_⟩
  · obtain ⟨_,_,m,_⟩ := (r _).mp h
    exact (u _).mpr m
  · obtain ⟨_,_,m,_⟩ := (q _).mp h
    exact (f _).mpr m
  intro s t hs ht l
  have m := (u _).mp hs
  have p := (f _).mp ht
  obtain ⟨tn,b⟩ := (extends_iff m p).mp l
  rw [r,q]
  constructor
  · rintro ⟨x,hx,_,mx,k⟩
    obtain ⟨y,my,u',eq⟩ := Emb.change_at (a := i) p (tx _ ma _ (mx.2 _ hi).1)
    have yn := (u' _ (at_top _ _) ne).symm.trans tn
    have l' : Extends M n A x y := by
      refine (extends_iff mx my).mpr ⟨yn,?_⟩
      intro j hj
      by_cases h : j = i
      · subst j
        exact (eq (below_top hi)).symm
      exact (k _ hj h).symm.trans ((b _ hj).trans (u' _ (below_top hj) h))
    have hy := (f _).mpr my
    refine ⟨y,(e _).mpr ⟨(d.2.2 _ _ (d.1 _ hx) hy l').mp hx,(guard _).mpr ⟨hy,?_⟩⟩,p,my,u'⟩
    rw [yn,eq (below_top hi)]
    exact (mx.2 _ hi).1
  · rintro ⟨y,hy,_,my,k⟩
    obtain ⟨yb,ye⟩ := (e _).mp hy
    have yn := (k _ (at_top _ _) ne).symm.trans tn
    have yi := ((guard _).mp ye).2
    rw [yn] at yi
    obtain ⟨x,mx,d',eq⟩ := Emb.change_at (a := i) m yi
    refine ⟨x,(d.2.2 _ _ ((u _).mpr mx) ((f _).mpr my) ?_).mpr yb,m,mx,d'⟩
    refine (extends_iff mx my).mpr ⟨yn,?_⟩
    intro j hj
    by_cases h : j = i
    · subst j
      exact eq hi
    exact (d' _ hj h).symm.trans ((b _ hj).trans (k _ (below_top hj) h))

end IU13B1.Large.Lift
