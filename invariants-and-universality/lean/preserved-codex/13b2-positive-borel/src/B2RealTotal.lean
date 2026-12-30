import B2RealInverse
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

theorem lineModel.singletonEvent (h : lineModel V X b Y) (i : V.mem x Y) :
    orderEvent V Y (fun t => t = x) := by
  obtain ⟨U,q⟩ := V.cut Y (V.env x) (fun s => s 0 ≠ s 1) (by int16410)
  change ∀ t, V.mem t U ↔ V.mem t Y ∧ t ≠ x at q
  have o : lineOpen V Y b U := by
    refine ⟨fun _ n => ((q _).mp n).1,?_⟩
    intro y j v
    obtain ⟨a,d⟩ := (q _).mp v
    obtain ⟨_,m,r⟩ := h.1.small (h.sub _ i) j d
    obtain ⟨_,l,t⟩ := h.open_all.2 _ j a
    obtain ⟨_,p,l₁,l₂⟩ := InternalTree.larger m l
    exact ⟨_,p,fun _ n w => (q _).mpr ⟨t _ n (InternalTree.shrink w l₂),
      fun e => r _ n e (InternalTree.shrink w l₁)⟩⟩
  obtain ⟨D,j⟩ := V.cut Y (V.env U) (fun s => ¬ V.mem (s 0) (s 1)) (by int16410)
  change ∀ t, V.mem t D ↔ V.mem t Y ∧ ¬V.mem t U at j
  exact ⟨D,⟨fun _ m => ((j _).mp m).1,fun _ s u =>
    s.complement _ _ (u _ (h.opens.mp o)) j⟩,fun _ a => by rw [j,q]; simp [a]⟩

def orderTotalConclusion (V : ZFCModel.{0}) :=
  ∀ X b Y, lineModel V X b Y → ∀ u, V.Map u Y Y →
    (∀ v, orderBorelMap V Y v → orderEvent V Y (fun x => V.app u x = V.app v x)) →
    orderBorelMap V Y u

theorem orderBT.totalMaps (p : orderBT V) : orderTotalConclusion V := by
  intro X b Y h u m a
  obtain ⟨H,t⟩ := V.cartesian Y Y
  have row (x y) (i : V.mem x Y) : V.atPair u x y ↔ V.app u x = y :=
    ⟨map_at m,fun l => l ▸ (m.2 _ i).2⟩
  apply orderGraph_map h t m
  apply p _ _ _ _ h t
  · intro z r
    obtain ⟨x,i,rfl⟩ := m.1 _ r
    exact (product_entry t _ _).mpr ⟨i,(m.2 _ i).1⟩
  · intro x i
    obtain ⟨B,v,w⟩ := h.singletonEvent (m.2 _ i).1
    exact ⟨B,v,fun _ n => (w _ n).trans (eq_comm.trans (row _ _ i).symm)⟩
  intro v d
  obtain ⟨B,l,j⟩ := a _ d.borel
  exact ⟨B,l,fun _ i => (j _ i).trans (row _ _ i).symm⟩

end IU13B2.Dyadic.InternalTree.Loom
