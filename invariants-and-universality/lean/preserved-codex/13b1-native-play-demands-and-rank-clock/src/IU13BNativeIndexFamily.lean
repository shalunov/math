import IU13BTowerGraphs
set_option autoImplicit false
set_option warningAsError true

namespace IU13B1.Views.Native
open IU16410 IU16410.ZFCModel IU13B1.Towers IU13B1.Projection

variable {M : ZFCModel.{0}} {κ I N Pfx Q a X : M.obj}

/-- A genuine internal family of inverse restrictions of the one fixed
rising assignment along the original rank embeddings. Each named
restriction is selected internally; on every overlap they read the
same original slot, and inclusions follow from the actual slot maps. -/
theorem index_family (o : M.Ordinal κ) (omega : M.mem M.omega κ)
    (ar : Rising M a κ X) (lengths : M.Map N I M.omega)
    (layouts : M.Map Pfx I Q)
    (index : ∀ i, M.mem i I → Rising M (M.app Pfx i) (M.app N i) κ) :
    ∃ V b, M.Product κ X V ∧ M.Map b I (M.power V) ∧
      (∀ i, M.mem i I → Rising M (M.app b i) (M.app N i) X ∧
        Change M a (M.app Pfx i) (M.app b i)) ∧
      (∀ i j k, M.mem i I → M.mem j I → M.mem k (M.app N i) → M.mem k (M.app N j) →
        M.app (M.app Pfx i) k = M.app (M.app Pfx j) k →
        M.app (M.app b i) k = M.app (M.app b j) k) ∧
      ∀ i j, M.mem i I → M.mem j I → M.sub (M.app Pfx i) (M.app Pfx j) →
        M.sub (M.app b i) (M.app b j) := by
  obtain ⟨V,prod⟩ := M.cartesian κ X
  obtain ⟨_,r⟩ := M.relate I (M.power V)
    (push N (push Pfx (push X (M.env a))))
    (fun s => ∃ n p, M.atPair (s 2) (s 0) n ∧ M.atPair (s 3) (s 0) p ∧
      Rising M (s 1) n (s 4) ∧ Change M (s 5) p (s 1))
    (by unfold Rising Change; sets16410)
  change M.Rel I (M.power V) _ (fun i w => ∃ n p, M.atPair N i n ∧
    M.atPair Pfx i p ∧ Rising M w n X ∧ Change M a p w) at r
  obtain ⟨b,bm,recv⟩ := select r (fun i hi => by
    have n := lengths.2 _ hi
    obtain ⟨w,wr,c⟩ := compose_rising (index _ hi) ar
    have prodw : M.mem w (M.power V) := by
      apply (M.laws.power_spec _ _).mpr
      intro t ht
      obtain ⟨x,hx,e⟩ := wr.1.1 _ ht
      exact (prod _).mpr ⟨x,_,o.1 _ (o.1 _ omega _ n.1) _ hx,(wr.1.2 _ hx).1,e⟩
    exact ⟨w,prodw,_,_,n.2,(layouts.2 _ hi).2,wr,c⟩)
  have row (i : M.obj) (hi : M.mem i I) :
      Rising M (M.app b i) (M.app N i) X ∧ Change M a (M.app Pfx i) (M.app b i) := by
    obtain ⟨n,p,ln,lp,pw,cw⟩ := recv i hi
    rw [map_at lengths ln,map_at layouts lp]
    exact ⟨pw,cw⟩
  have overlap (i j k : M.obj) (hi : M.mem i I) (hj : M.mem j I)
      (ki : M.mem k (M.app N i)) (kj : M.mem k (M.app N j))
      (same : M.app (M.app Pfx i) k = M.app (M.app Pfx j) k) :
      M.app (M.app b i) k = M.app (M.app b j) k := by
    have vi := row i hi
    have vj := row j hj
    exact (vi.2.equal (index i hi).1 ar.1 vi.1.1 ki).trans
      ((congrArg (M.app a) same).trans (vj.2.equal (index j hj).1 ar.1 vj.1.1 kj).symm)
  refine ⟨V,b,prod,bm,row,overlap,?_⟩
  intro i j hi hj inc t ht
  have vi := row i hi
  have vj := row j hj
  obtain ⟨k,hk,eq⟩ := vi.1.1.1 _ ht
  have pi := (index i hi).1.2 _ hk
  have pj := inc _ pi.2
  have kj := (pair_domain (index j hj).1 pj).1
  have e := overlap i j k hi hj hk kj (map_at (index j hj).1 pj).symm
  rw [eq,e]
  exact (vj.1.1.2 _ kj).2

end IU13B1.Views.Native

