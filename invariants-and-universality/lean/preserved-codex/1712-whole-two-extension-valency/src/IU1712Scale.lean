import IU1712Orders
import IU1772PaletteBoundRoom
/-! The ground has the required common scale. GCH gives the successor
arithmetic. The recursion uses an internal cofinal map and the precise
membership test, without an external choice along the ordinal D. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4500000
noncomputable section
universe u
namespace IU1712.Pairing
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
open MixedBV.Ground.Relative.Native Signed Fusion Uniform Indices
variable {M D L V a : ZFSet.{u}}

theorem common_scale (W : Space M) (ac : Indexing M) (t : Target M a L)
    (h : Hyp M D L) : ∃ V ∈ M, Scale M D L V := by
  obtain ⟨O,om,o,_⟩ := t.gap
  have strong : StrongLimit M L := by
    apply Singulars.strong W h om o W (fun _ p => p) h.bound h.singular
    intro x xl ix
    obtain ⟨b,bm,n,p⟩ := h.gch x (W.down h.bound xl) ix
    exact ⟨_,bm,n,.inl p⟩
  have sq := Heads.infinite_square W h om o h.bound h.singular.1
  have d : Widths.LimitBase M L O := ⟨W,ac,h.bound,h.singular,strong,sq,om,o⟩
  have succ : PaletteBound.Successors M L := by
    intro x xl ix
    obtain ⟨b,bm,n,_⟩ := h.gch x (W.down h.bound xl) ix
    exact ⟨_,Singulars.strict_next W h om o W (fun _ p => p) h.bound h.singular xl ix n,
      n,Singulars.ground_successor W h om o bm ix n⟩
  exact scale_from_room W h (fun _ l => PaletteBound.greater d succ l) succ

theorem delta_infinite (h : Hyp M D L) (scale : Scale M D L V) : ¬ FiniteOrdinal D := by
  obtain ⟨i,hi,_⟩ := scale.1.2.2 D (delta_lt h)
  intro fin
  obtain ⟨j,hj,m⟩ := fin.2.1 ⟨i,hi,rfl⟩
  obtain ⟨x,hx,jx⟩ := Wires.limit_scale h scale j hj
  rcases m.2.2 _ hx with k|rfl
  · exact mem_asymm jx k
  exact mem_asymm jx jx

theorem pick_scale (B : GroundZF M)
    (down : ∀ {x y : ZFSet.{u}}, y ∈ M → x ∈ y → x ∈ M)
    (ac : Indexing M) (gch : GCH M) (t : Target M a L) :
    ∃ D ∈ L, Hyp M D L ∧ ∃ V ∈ M, Scale M D L V := by
  have W := spaceFrom B down t.bound
  obtain ⟨_,D,dl,h⟩ := t.setup W gch
  exact ⟨D,dl,h,common_scale W ac t h⟩

end IU1712.Pairing
end
