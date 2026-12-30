import IU13BNativeRule5PacketWitness
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- Model histories are precisely ordered pairs of an internal length and
a map of that length into the packet stock. Each projection is computed
on the original pair. -/
theorem gstar_history_rows (M : ZFCModel.{0}) (A : M.obj) :
    ∃ H X L W,
      (∀ p, M.mem p H ↔ ∃ n h, M.mem n M.omega ∧ M.Map h n A ∧ p = M.ordered n h) ∧
      M.Map L H M.omega ∧ M.Map W H X ∧
      ∀ p, M.mem p H → M.Map (M.app W p) (M.app L p) A ∧ p = M.ordered (M.app L p) (M.app W p) := by
  obtain ⟨P,prod⟩ := M.cartesian M.omega A
  let X := M.power P
  obtain ⟨B,pairs⟩ := M.cartesian M.omega X
  obtain ⟨H,cut⟩ := M.cut B (push M.omega (M.env A))
    (fun s => ∃ n h, M.mem n (s 1) ∧ M.Map h n (s 2) ∧ s 0 = M.ordered n h) (by sets16410)
  have rows (p) : M.mem p H ↔ ∃ n h, M.mem n M.omega ∧ M.Map h n A ∧ p = M.ordered n h := by
    refine (cut _).trans ⟨And.right,fun u => ⟨?_,u⟩⟩
    obtain ⟨n,h,nw,hm,rfl⟩ := u
    refine (pairs _).mpr ⟨n,h,nw,(M.laws.power_spec _ _).mpr ?_,rfl⟩
    intro z zh
    obtain ⟨i,hi,rfl⟩ := hm.1 _ zh
    exact (prod _).mpr ⟨_,_,M.omega_ord.1 _ nw _ hi,(hm.2 _ hi).1,rfl⟩
  obtain ⟨L,l⟩ := M.relate H M.omega (M.env A)
    (fun s => ∃ h, s 0 = M.ordered (s 1) h) (by sets16410)
  obtain ⟨W,w⟩ := M.relate H X (M.env A)
    (fun s => ∃ n, s 0 = M.ordered n (s 1)) (by sets16410)
  change M.Rel H M.omega L (fun p n => ∃ h, p = M.ordered n h) at l
  change M.Rel H X W (fun p h => ∃ n, p = M.ordered n h) at w
  have pair (p) (ph : M.mem p H) := (pairs _).mp ((cut _).mp ph).1
  obtain ⟨lm,lr⟩ := l.map (by
    intro p ph
    obtain ⟨n,h,nw,_,rfl⟩ := pair _ ph
    refine ⟨n,nw,⟨h,rfl⟩,?_⟩
    rintro n' _ ⟨h',e⟩
    exact (ordered_inj (M:=M) e).1.symm)
  obtain ⟨wm,wr⟩ := w.map (by
    intro p ph
    obtain ⟨n,h,_,hm,rfl⟩ := pair _ ph
    refine ⟨h,hm,⟨n,rfl⟩,?_⟩
    rintro h' _ ⟨n',e⟩
    exact (ordered_inj (M:=M) e).2.symm)
  refine ⟨H,X,L,W,rows,lm,wm,?_⟩
  intro p ph
  obtain ⟨n,h,_,hm,eq⟩ := (rows _).mp ph
  obtain ⟨_,le⟩ := lr _ ph
  obtain ⟨_,we⟩ := wr _ ph
  rw [(ordered_inj (M:=M) (le.symm.trans eq)).1,(ordered_inj (M:=M) (we.symm.trans eq)).2]
  exact ⟨hm,eq⟩
end IU13B2.Dyadic.InternalTree.Loom
