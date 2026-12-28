import LoomNames
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

theorem pair_origin (e : Inclusion V E) (m : V.Map f X Y) {a b : E.obj}
    (u : E.atPair (e.j f) a b) : ∃ x y, V.atPair f x y ∧ e.j x = a ∧ e.j y = b := by
  have l := lift_map e m
  obtain ⟨x,k,rfl⟩ := (e.members _ _).mp (pair_domain l u).1
  exact ⟨_,_,(m.2 _ k).2,rfl,(lift_app e m k).symm.trans (map_at l u)⟩

theorem active_old (e : Inclusion V E) (h : PairOK W s H) (i x : V.obj) :
    Active E E.omega (C E) (e.j s) (e.j i) (e.j x) ↔ Active V V.omega (C V) s i x := by
  have g : Active E E.omega (e.j (C V)) (e.j s) (e.j i) (e.j x) ↔
      Active V V.omega (C V) s i x := by
    rw [←e.natural]
    exact transferEx e (fun _ => transferOut e _ _ _ _ _ _)
  refine Iff.trans ?_ g
  constructor
  · rintro ⟨_,_,a⟩
    have b := (widen_out (scope e h) (old_space e)).mp a
    exact ⟨_,b.1,b⟩
  rintro ⟨_,k,b⟩
  exact ⟨_,old_space e _ k,(widen_out (scope e h) (old_space e)).mpr b⟩

theorem fault_old (e : Inclusion V E) (h : PairOK W s H)
    (m : Numbering V B f) (x y j n : V.obj) :
    Fault E E.omega (C E) (e.j f) (e.j s) (e.j H) (e.j x) (e.j y) (e.j j) (e.j n) ↔
      Fault V V.omega (C V) f s H x y j n := by
  constructor
  · rintro ⟨i,k,u,v,z,_,_,_,_,rfl,a,b,c,d⟩
    obtain ⟨t,r,w,l,r₀⟩ := pair_origin e m.2.1 a
    obtain rfl := e.inj _ _ r₀
    obtain ⟨i₀,k₀,u₀,v₀,rfl,t₀,t₁,t₂,t₃⟩ := (m.1 _).mp (pair_domain m.2.1 w).1
    rw [transferTag] at l
    obtain ⟨rfl,rfl,rfl,rfl⟩ := tag_fields E _ _ _ _ _ _ _ _ l.symm
    rw [e.mem,e.mem,active_old e h] at c
    exact ⟨_,_,_,_,_,t₀,t₁,(V.laws.power_spec _ _).mpr (down t₂ (V.omega_ord.1 _ t₁)),
      (V.laws.power_spec _ _).mpr (down t₃ (V.omega_ord.1 _ t₀)),rfl,w,
      (transferWord e _ _ _).mp b,c,mt (transferWord e _ _ _).mpr d⟩
  rintro ⟨i,k,u,v,z,t₀,t₁,t₂,t₃,rfl,a,b,c,d⟩
  refine ⟨_,_,_,_,_,(digit e _).mpr ⟨_,t₀,rfl⟩,(digit e _).mpr ⟨_,t₁,rfl⟩,old_space e _ ((e.mem _ _).mpr t₂),
    old_space e _ ((e.mem _ _).mpr t₃),transferTag e _ _ _ _,(e.graph _ _ _).mpr a,
    (transferWord e _ _ _).mpr b,?_,mt (transferWord e _ _ _).mp d⟩
  rw [e.mem,e.mem,active_old e h]
  exact c

end IU13B2.Dyadic.InternalTree.Loom
