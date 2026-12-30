import IU13B1Elementary

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

namespace IU13B2.Dyadic.InternalTree.Loom

variable {M : ZFCModel.{0}}

/-- The graph of one genuine scalar copy is determined by the two original
quotient evaluations and the predecessor map on the actual function stock. -/
def ScalarCopyGraphCode (M : ZFCModel.{0}) (q q' p k : M.obj) :=
  ∀ x y, M.atPair k x y ↔ ∃ f f', M.atPair q f x ∧
    M.atPair p f f' ∧ M.atPair q' f' y

theorem scalar_copy_graph_from_exact_read {H H' T T' q q' X Y p k : M.obj}
    (qm : M.Map q H T) (qm' : M.Map q' H' T') (qo : M.Onto q H T)
    (pm : M.Map p X Y) (inX : M.sub H X)
    (toH' : ∀ f, M.mem f H → M.mem (M.app p f) H')
    (km : M.Map k T T')
    (read : ∀ f, M.mem f H → M.app k (M.app q f) = M.app q' (M.app p f)) :
    ScalarCopyGraphCode M q q' p k := by
  intro x y
  constructor
  · intro xy
    obtain ⟨f,fh,fx⟩ := qo _ (pair_domain km xy).1
    have pf := (pm.2 _ (inX _ fh)).2
    have fq := (qm'.2 _ (toH' _ fh)).2
    have ky : M.app q' (M.app p f) = y :=
      (read _ fh).symm.trans ((congrArg (M.app k) fx).trans (map_at km xy))
    exact ⟨f,_,fx ▸ (qm.2 _ fh).2,pf,ky ▸ fq⟩
  · rintro ⟨f,f',xf,ff',f'y⟩
    have fh := (pair_domain qm xf).1
    have mf := (qm.2 _ fh).1
    have ky : M.app k x = y := by
      rw [← map_at qm xf,read _ fh,map_at pm ff',map_at qm' f'y]
    exact ky ▸ ((map_at qm xf) ▸ (km.2 _ mf).2)

theorem scalar_copy_graph_unique {q q' p k l T T' : M.obj}
    (km : M.Map k T T') (lm : M.Map l T T')
    (a : ScalarCopyGraphCode M q q' p k) (b : ScalarCopyGraphCode M q q' p l) : k = l := by
  apply M.laws.ext
  intro z
  constructor
  · intro zk
    obtain ⟨x,_,rfl⟩ := km.1 _ zk
    exact (b _ _).mpr ((a _ _).mp zk)
  · intro zl
    obtain ⟨x,_,rfl⟩ := lm.1 _ zl
    exact (a _ _).mpr ((b _ _).mp zl)

def IndexedScalarCopyGraph (M : ZFCModel.{0}) (Q Q' p i k : M.obj) :=
  ∃ q q', M.atPair Q i q ∧ M.atPair Q' i q' ∧ ScalarCopyGraphCode M q q' p k

/-- Form the common internal roster of one canonical scalar copy per support.
All copies are chosen over the same bounded product graph stock. -/
theorem actual_indexed_scalar_copy_map {I L L' Q Q' S S' p A A' : M.obj}
    (qm : M.Map Q I S) (qm' : M.Map Q' I S')
    (bd : ∀ i, M.mem i I → M.sub (M.app L i) A)
    (bd' : ∀ i, M.mem i I → M.sub (M.app L' i) A')
    (localCopy : ∀ i, M.mem i I → ∃ k, Elementary M (M.app L i) (M.app L' i) k ∧
      ScalarCopyGraphCode M (M.app Q i) (M.app Q' i) p k) :
    ∃ F N, M.Map N I F ∧
      ∀ i, M.mem i I → Elementary M (M.app L i) (M.app L' i) (M.app N i) ∧
        ScalarCopyGraphCode M (M.app Q i) (M.app Q' i) p (M.app N i) := by
  obtain ⟨C,cc⟩ := M.cartesian A A'
  obtain ⟨R,rr⟩ := M.relate I (M.power C) (push Q (push Q' (M.env p)))
    (fun s => IndexedScalarCopyGraph M (s 2) (s 3) (s 4) (s 0) (s 1))
    (by unfold IndexedScalarCopyGraph ScalarCopyGraphCode; sets16410)
  change M.Rel I (M.power C) R (IndexedScalarCopyGraph M Q Q' p) at rr
  obtain ⟨N,nm,nr⟩ := select rr (by
    intro i ii
    obtain ⟨k,e,h⟩ := localCopy _ ii
    have sub : M.sub k C := by
      intro z zk
      obtain ⟨x,xx,rfl⟩ := e.1.1 _ zk
      exact (cc _).mpr ⟨x,_,bd _ ii _ xx,bd' _ ii _ (e.1.2 _ xx).1,rfl⟩
    exact ⟨k,(M.laws.power_spec _ _).mpr sub,_,_,(qm.2 _ ii).2,(qm'.2 _ ii).2,h⟩)
  refine ⟨_,N,nm,?_⟩
  intro i ii
  obtain ⟨q,q',qi,qi',selected⟩ := nr _ ii
  rw [← map_at qm qi,← map_at qm' qi'] at selected
  obtain ⟨k,el,cert⟩ := localCopy _ ii
  have equal : M.app N i = k := M.laws.ext _ _ (fun z => by
    constructor
    · intro zz
      have kn := (nm.2 _ ii).1
      have zzC := ((M.laws.power_spec _ _).mp kn) _ zz
      obtain ⟨x,y,_,_,rfl⟩ := (cc _).mp zzC
      exact (cert _ _).mpr ((selected _ _).mp zz)
    · intro zz
      obtain ⟨x,_,rfl⟩ := el.1.1 _ zz
      exact (selected _ _).mpr ((cert _ _).mp zz))
  exact ⟨equal.symm ▸ el,selected⟩

end IU13B2.Dyadic.InternalTree.Loom
