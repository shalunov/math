import IU1643DGround

namespace InvariantsUniversality.FixedMoving.Decoder
open Cardinal Order InvariantsUniversality.MissingColors Iteration FOL
noncomputable section
open scoped Classical Cardinal

variable {D : Book} {M : Set V} {G : Set P}

def unitQ : V := {∅}
def unitGraph (y : V) : V := {ZFSet.pair ∅ y}

theorem ext_empty (g : Ground D M G) : (∅ : V) ∈ extensionM g := by
  have e : (∅ : V) ∈ M := g.elementary.terms [] (by simp [elem]) .nil
  exact ground_in_extension g (π_empty M ▸ π_world g e)

open IUActualGroundForcing in
theorem ext_two (g : Ground D M G) {x y : V} (hx : x ∈ extensionM g) (hy : y ∈ extensionM g) :
    ({x,y} : V) ∈ extensionM g := by
  let J := internal g
  let U := filterM g
  obtain ⟨a,ha,hna,rfl⟩ := (mem_extension J U _).mp hx
  obtain ⟨b,hb,hnb,rfl⟩ := (mem_extension J U _).mp hy
  obtain ⟨p,hp⟩ := (genericM g).nonempty
  let τ : V := {ZFSet.pair a p.val,ZFSet.pair b p.val}
  have B := ((checked_fragment g).checkFragment J).toGroundBase
  have z := J.down J.carrier_mem p.property
  have ht : τ ∈ world g := B.upair (B.pair ha z) (B.pair hb z)
  refine (mem_extension J U _).mpr ⟨τ,ht,(hereditaryName_iff J _).mpr ?_,?_⟩
  · intro e he
    simp only [τ,ZFSet.mem_pair] at he
    rcases he with h|h
    · exact ⟨a,p,h,hna⟩
    · exact ⟨b,p,h,hnb⟩
  · apply ZFSet.ext
    intro u
    rw [mem_val]
    simp only [τ,ZFSet.mem_pair,ZFSet.pair_inj]
    constructor
    · rintro (h|h)
      · exact ⟨a,p,Or.inl ⟨rfl,rfl⟩,hp,h⟩
      · exact ⟨b,p,Or.inr ⟨rfl,rfl⟩,hp,h⟩
    · rintro ⟨c,_,hc,_,rfl⟩
      rcases hc with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact Or.inl rfl
      · exact Or.inr rfl

theorem ext_one (g : Ground D M G) {x : V} (hx : x ∈ extensionM g) :
    ({x} : V) ∈ extensionM g := by simpa using ext_two g hx hx

theorem ext_unit (g : Ground D M G) {x : V} (hx : x ∈ extensionM g) :
    unitGraph x ∈ extensionM g :=
  ext_one g (ext_two g (ext_one g (ext_empty g)) (ext_two g (ext_empty g) hx))

theorem unit_at (a d : V) : ZFSet.pair ∅ a ∈ unitGraph d ↔ a = d := by
  simp [unitGraph,ZFSet.pair_inj]

theorem unit_minimum (g : Ground D M G) (s : Axes) (h : Single (some (extensionM g)) s)
    {T : V} (ht : T ∈ extensionM g) (mt : BMap s.input s.B T) :
    unitQ ∈ extensionM g ∧ Minimum (some (extensionM g)) s unitQ := by
  obtain ⟨d,hd,md,b⟩ := h
  have e : (∅ : V) ∈ unitQ := ZFSet.mem_singleton.mpr rfl
  refine ⟨ext_one g (ext_empty g),⟨_,ext_unit g hd,⟨?_,?_⟩,?_⟩,?_⟩
  · intro z hz
    exact ⟨_,e,_,hd,ZFSet.mem_singleton.mp hz⟩
  · intro x hx
    obtain rfl : x = ∅ := ZFSet.mem_singleton.mp hx
    exact ⟨d,hd,(unit_at ..).mpr rfl,md,fun _ _ v => (unit_at ..).mp v⟩
  · intro Z hZ mZ
    exact ⟨_,e,d,hd,(unit_at ..).mpr rfl,b _ hZ mZ⟩
  · intro J hJ F _ r
    obtain ⟨j,hj,_⟩ := r.2 T ht mt
    refine ⟨_,ext_unit g (transitive_extension g hJ hj),⟨?_,?_⟩,?_⟩
    · intro z hz
      exact ⟨_,e,j,hj,ZFSet.mem_singleton.mp hz⟩
    · intro x hx
      obtain rfl : x = ∅ := ZFSet.mem_singleton.mp hx
      exact ⟨j,hj,(unit_at ..).mpr rfl,fun _ _ v => (unit_at ..).mp v⟩
    · intro x hx y hy _ _ _ _
      exact (ZFSet.mem_singleton.mp hx).trans (ZFSet.mem_singleton.mp hy).symm

theorem single_from_unit {W : V} {s : Axes} (h : Minimum (some W) s unitQ) :
    Single (some W) s := by
  obtain ⟨F,_,m,n⟩ := h.1
  obtain ⟨d,hd,_,md,u⟩ := m.2 ∅ (ZFSet.mem_singleton.mpr rfl)
  refine ⟨d,hd,md,?_⟩
  intro T hT t
  obtain ⟨i,hi,d',hd',e,v⟩ := n T hT t
  obtain rfl : i = ∅ := ZFSet.mem_singleton.mp hi
  exact u _ hd' e ▸ v

end
end InvariantsUniversality.FixedMoving.Decoder
