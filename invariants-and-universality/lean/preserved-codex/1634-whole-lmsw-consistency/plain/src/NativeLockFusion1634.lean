import NativeRowFusion1634

/-! Fusion of the coherent block. The old intersections are read from
a common later condition in each ground chain. -/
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


abbrev Outer (v : Scale V) := rows V v.c V.omegaTwo V.omegaTwo
abbrev Inner (v : Scale V) := rows V v.c V.omegaTwo V.omegaOne

variable {v : Scale V}

theorem unpack (h : (block v).valid p) :
    (Outer v).valid (π₀ V p) ∧ (Inner v).valid (π₁ V p) ∧
      p = V.ordered (π₀ V p) (π₁ V p) ∧ V.sub (π₁ V (π₁ V p)) (π₁ V (π₀ V p)) := by
  obtain ⟨⟨x,y,i,j,rfl⟩,a,b,d,r,e,s,w,t,u,l⟩ := h
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) w
  rw [π₀_pair,π₁_pair]
  refine ⟨i,j,rfl,?_⟩
  rwa [t,u,π₁_pair,π₁_pair]

theorem compose {a b : V.obj} (i : (Outer v).valid a) (j : (Inner v).valid b)
    (h : V.sub (π₁ V b) (π₁ V a)) : (block v).valid (V.ordered a b) :=
  ⟨pair_valid.mpr ⟨i,j⟩,a,b,_,_,_,_,rfl,row_eq i,row_eq j,h⟩

theorem projection (e : Refines (block v) p q) :
    Refines (Outer v) (π₀ V p) (π₀ V q) ∧ Refines (Inner v) (π₁ V p) (π₁ V q) := by
  have u := unpack e.1
  have w := unpack e.2.1
  have k : Refines (pairOrder V (Outer v) (Inner v)) p q := ⟨e.1.1,e.2.1.1,e.2.2⟩
  rw [u.2.2.1,w.2.2.1] at k
  exact pair_refines.mp k

theorem refine_pair {a b : V.obj} (i : Refines (Outer v) a (π₀ V p))
    (j : Refines (Inner v) b (π₁ V p)) (hp : (block v).valid p)
    (s : V.sub (π₁ V b) (π₁ V a)) : Refines (block v) (V.ordered a b) p :=
  ⟨compose i.1 j.1 s,hp,_,_,_,_,rfl,(unpack hp).2.2.1,i.2.2,j.2.2⟩

theorem block_closed (v : Scale V) : Closed (block v) := by
  intro p hp A sz x line
  by_cases h : ∃ y, V.mem y A
  swap
  · exact ⟨p,self hp,fun _ u => (h ⟨_,u⟩).elim⟩
  have top : Run V v.c V.omegaTwo V.omegaTwo A (π₀ V) :=
    ⟨fun _ u => (unpack (x _ u).1).1,fun _ _ u w => (line _ _ u w).imp
      (fun i => (projection i).1) (fun i => (projection i).1)⟩
  have bot : Run V v.c V.omegaTwo V.omegaOne A (π₁ V) :=
    ⟨fun _ u => (unpack (x _ u).1).2.1,fun _ _ u w => (line _ _ u w).imp
      (fun i => (projection i).2) (fun i => (projection i).2)⟩
  obtain ⟨d,r,_,i,f⟩ := row_fusion (inf_one V) V.laws.omegaTwo_spec
    (IU16410.ZFCModel.trans sz (sub_bound (inf_sub (inf_one V)))) (fieldDF V false) top
  obtain ⟨e,s,_,j,g⟩ := row_fusion ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec sz
    (fieldDF V true) bot
  have sub : V.sub s r := by
    intro y hy
    obtain ⟨_,l,t⟩ := (j _).mp hy
    exact (i _).mpr ⟨_,l,(unpack (x _ l).1).2.2.2 _ t⟩
  have all (y) (hy : V.mem y A) :=
    refine_pair (f _ hy) (g _ hy) (x _ hy).1 (by rw [π₁_pair,π₁_pair]; exact sub)
  obtain ⟨_,m⟩ := h
  exact ⟨_,(all _ m).trans (x _ m),all⟩

theorem base_top (v : Scale V) : Top (block v) (base V) := by
  have z := V.laws.infinity.1.1
  have h := lock_base V v.c V.omegaTwo V.omegaOne
    (inf_sub (inf_one V) _ z) (inf_sub (inf_two V) _ z)
  refine ⟨h,fun p hp => ⟨hp,h,_,_,_,_,(unpack hp).2.2.1,rfl,?_,?_⟩⟩
  · exact ⟨_,_,_,_,row_eq (unpack hp).1,rfl,fun _ i => (V.laws.empty_spec _ i).elim,
      fun _ i => (V.laws.empty_spec _ i).elim,fun _ _ i => (V.laws.empty_spec _ i).elim⟩
  · exact ⟨_,_,_,_,row_eq (unpack hp).2.1,rfl,fun _ i => (V.laws.empty_spec _ i).elim,
      fun _ i => (V.laws.empty_spec _ i).elim,fun _ _ i => (V.laws.empty_spec _ i).elim⟩

theorem plain_one {D : Orders v} (a : D.Choices) :
    (carrier D.ground_codes.plain a.minimal.full (V.ordered V.empty (base V))).Card
      (inc a.minimal.full (V.ordered V.empty (base V)) V.omegaOne) :=
  product_one D.ground_codes.locks D.ground_codes.reals _ (reverseBox _ _)
    (block_closed v) (real_ccc D).2 _ a.top₀

end Lock
end
end IU1634.Native
