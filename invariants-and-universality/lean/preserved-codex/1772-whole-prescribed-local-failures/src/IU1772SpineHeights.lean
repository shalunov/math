import IU1772SpineContinuous
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Spines
open IUActualGroundForcing ZFSet Thin
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


theorem above_index (ot : OrdinalSet t) (s : SequenceOn t A F)
    (p : pair i y ∈ F) : i ⊆ y := by
  induction i using ZFSet.inductionOn generalizing y with
  | _ i ih =>
    intro z zi
    obtain ⟨it,yt⟩ := pair_mem_prod.mp (s.1.1 p)
    have zt := ot.1 _ it _ zi
    obtain ⟨w,q,_⟩ := s.1.2 _ zt
    have wy := rises s q p zi
    rcases ot.2.2 _ zt _ (ot.1 _ yt _ wy) with h|h|h
    · exact ot.2.1 _ yt _ wy _ h
    · exact h.symm ▸ wy
    have u := ih _ zi q h
    exact (mem_asymm u u).elim

theorem nonlimit (k : Step i j) : ¬LimitIndex j := by
  intro h
  obtain ⟨y,l,r⟩ := h.2 _ k.1
  rcases k.2.2 _ l with b|b
  · exact mem_asymm b r
  subst y
  exact mem_asymm r r

theorem on_row (s : SequenceOn t A F) (p : pair j y ∈ F) (k : Step i j) :
    y ∈ A := by
  obtain ⟨jt,yt⟩ := pair_mem_prod.mp (s.1.1 p)
  exact (s.2 _ jt _ yt p).1.2.resolve_left (nonlimit k)

theorem trace_iff (W : Space N) (tm : t ∈ N) (ot : OrdinalSet t)
    (s : SequenceOn t A F) (zt : z ∈ t) :
    TraceAt N t F i z ↔ pair i z ∈ F := by
  refine ⟨?_,fun p => ⟨z,W.down tm zt,p,fun _ _ => Iff.rfl⟩⟩
  rintro ⟨w,_,p,r⟩
  have wt := (pair_mem_prod.mp (s.1.1 p)).2
  have eq : w = z := ZFSet.ext fun v =>
    ⟨fun h => (r _ (ot.1 _ wt _ h)).mpr h,fun h => (r _ (ot.1 _ zt _ h)).mp h⟩
  exact eq ▸ p

theorem successor_traces (W : Space N) (tm : t ∈ N) (ot : OrdinalSet t)
    (s : SequenceOn t A F) : Successors N t F := by
  intro i _ j jt k
  obtain ⟨z,p,_⟩ := s.1.2 _ jt
  have zt := (pair_mem_prod.mp (s.1.1 p)).2
  refine ⟨z,W.down tm zt,p,above_index ot s p k.1,z,zt,fun _ _ => Iff.rfl,?_⟩
  intro a ai r rt ar w wt tr
  have rj : r ∈ j := by
    rcases ot.2.2 _ rt _ (ot.1 _ jt _ k.1) with l|l|l
    · exact ot.2.1 _ jt _ k.1 _ l
    · exact l.symm ▸ k.1
    rcases ar.2.2 _ l with h|h
    · exact (mem_asymm ai h).elim
    subst a
    exact (mem_asymm ai ai).elim
  exact rises s ((trace_iff W tm ot s wt).mp tr) p rj

end MixedBV.Ground.Relative.Native.Signed.Fusion.Spines
end
