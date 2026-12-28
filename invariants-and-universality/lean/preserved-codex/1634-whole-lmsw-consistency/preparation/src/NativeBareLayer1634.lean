import NativeNegative1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}
variable {v : Scale V} {D : Orders v}


abbrev pad (V : ZFCModel.{0}) (p : V.obj) := V.ordered V.empty p

theorem padded (D : Orders v) (h : (block v).valid p) : D.plain.valid (pad V p) :=
  pair_valid.mpr ⟨zero_valid V.laws.infinity.1.1 _,h⟩

theorem strip {x : V.obj} (l : Refines D.plain p (V.ordered x q)) :
    Refines (block v) (π₁ V p) q := by
  obtain ⟨i,j,_,_,eq⟩ := l.1
  rw [eq] at l ⊢
  rw [π₁_pair]
  exact (pair_refines.mp l).2

theorem bare_layer (D : Orders v) : Nonempty (Layer (block v) (Outer v)) := by
  obtain ⟨b,g⟩ := cell_mask D
  obtain ⟨c,w⟩ := pair_mask D
  obtain ⟨m,u⟩ := Mask.together (omegaInf V) b c
  let U := fun p => (block v).valid p ∧ Normal V (pad V p)
  have pd : InternalFn V (pad V) := fun i => (DF.const _ _).ordered i
  let t : Mask V V.omega U := m.pull pd (fun _ h => ⟨padded D h.1,h.2⟩)
  refine ⟨⟨π₀ V,fieldDF V false,fun _ h => (unpack h).1,fun _ _ h => (projection h).1,?_,
    fun p => Normal V (pad V p),?_,?_,t,?_⟩⟩
  · intro p r hp l
    have b := unpack hp
    have s := fun y h => (row_le l).2.1 y (b.2.2.2 _ h)
    exact ⟨_,refine_pair l (self b.2.1) hp s,π₀_pair _ _ _⟩
  · intro Z C p x y a _ _
    exact DP.sub (domDF V (pd a)) (fieldDF V false (argDF V (pd a)))
  · intro p hp
    obtain ⟨x,l,d⟩ := normalize (padded D hp)
    refine ⟨_,strip l,?_⟩
    simpa only [Normal,dom,rowsOf,lower,upper,res,arg,pad,π₁_pair] using d
  intro p q hp hq np nq comp fit
  obtain ⟨x,y⟩ := u _ _ (show m.Fits (pad V p) (pad V q) from fit)
  have a := padded D hp
  have h := padded D hq
  have grid := g _ _ ⟨a,np⟩ ⟨h,nq⟩ x
  have cc : Comparable (Outer v) (upper V (pad V p)) (upper V (pad V q)) := by
    simpa only [upper,pad,arg,π₁_pair] using comp
  have locks := w _ _ ⟨a,np⟩ ⟨h,nq⟩ cc y
  have k : Compatible D.few (lead V (pad V p)) (lead V (pad V q)) := by
    simp only [lead,pad,π₀_pair]
    have i : D.few.valid V.empty := zero_valid V.laws.infinity.1.1 _
    exact ⟨_,self i,self i⟩
  have co : Compatible D.plain (pad V p) (pad V q) := by
    rcases cc with l|l
    · exact merge a h k l grid locks
    exact (merge h a k.symm l grid.symm locks.symm).symm
  obtain ⟨r,z,l⟩ := co
  exact ⟨_,strip z,strip l⟩

theorem block_scale (a : D.Choices) :
    CorrectScale D.ground_codes.locks a.minimal.right (base V) v := by
  have h := ((a.minimal.factor _ _).mp a.top₀).2
  apply scale_correct _ _ h
  rintro x ⟨m,rfl|l⟩
  · exact (world _ _ h).natural
  rcases V.laws.omegaOne_spec.2.2 _ m l with rfl|y
  · exact closed_one _ (block_closed v) _ h
  rcases V.laws.omegaTwo_spec.2.2 _ m y with rfl|z
  · obtain ⟨s⟩ := bare_layer D
    exact s.second v _ (row_coded _ _ _ _) (outer_closed v) _ h
  exact chain_preserves _ _ h (plain_chain D).1 (inf_two V) m z
end Lock
end
end IU1634.Native
