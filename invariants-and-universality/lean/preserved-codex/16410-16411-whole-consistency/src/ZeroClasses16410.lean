import CauchyMetric16410
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 40000000
set_option maxRecDepth 15000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {G H : GroupCode M}
variable {Q d e u v w x y z : M.obj}

def ZeroDist (d x y : M.obj) : Prop := ∀ q : Radius M, q.small d x y

theorem zero_transfer (D : MetricCuts G d)
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier)
    (hu : M.mem u G.carrier) (hv : M.mem v G.carrier)
    (xu : ZeroDist d x u) (yv : ZeroDist d y v) (q : Radius M) (h : q.small d x y) :
    q.small d u v := by
  obtain ⟨a,l,n,r⟩ := D.rounded _ _ hx hy _ h
  obtain ⟨t,k⟩ := pad_price D l n
  exact k _ _ _ _ hx hy hu hv r (xu t) (yv t)

theorem zero_symm (D : MetricCuts G d)
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier)
    (h : ZeroDist d x y) : ZeroDist d y x := fun q => D.symm _ _ hx hy q (h q)

theorem zero_trans (D : MetricCuts G d)
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) (hz : M.mem z G.carrier)
    (p : ZeroDist d x y) (r : ZeroDist d y z) : ZeroDist d x z :=
  fun q => zero_transfer D hx hy hx hz (D.diag _ hx) r q (p q)

def RawZero (M : ZFCModel.{0}) (o z d x y : M.obj) : Prop :=
  ∀ i j, IsRadius M o z i j → CutTest M d x y i j

theorem dRawZero (M : ZFCModel.{0}) (o z d x y : Nat) :
    M.D (fun s => RawZero M (s o) (s z) (s d) (s x) (s y)) := by
  unfold RawZero
  repeat first | apply dCutTest | apply dIsRadius | apply D.every | apply D.imp

theorem raw_zero_iff : RawZero M M.omega M.empty d x y ↔ ZeroDist d x y :=
  ⟨fun h q => (cut_test_iff q _ _ _).mp (h _ _ (radius_valid q)),
   fun h _ _ w => (cut_test_iff (actual_radius w) _ _ _).mpr (h (actual_radius w))⟩

structure SectionZero (G : GroupCode M) (d f : M.obj) : Prop where
  map : M.Map f G.carrier G.carrier
  near : ∀ x, M.mem x G.carrier → ZeroDist d x (M.app f x)
  same : ∀ x y, M.mem x G.carrier → M.mem y G.carrier → ZeroDist d x y → M.app f x = M.app f y

theorem section_zero (D : MetricCuts G d) : ∃ f, SectionZero G d f := by
  obtain ⟨r,R⟩ := M.relate G.carrier (M.power G.carrier)
    (push M.omega (push M.empty (push d (M.env G.carrier))))
    (fun s => ∀ y, M.mem y (s 1) ↔ M.mem y (s 5) ∧ RawZero M (s 2) (s 3) (s 4) (s 0) y)
    (by apply ZFCModel.D.every; apply ZFCModel.D.iff; apply ZFCModel.D.atom; apply ZFCModel.D.both; apply ZFCModel.D.atom; exact dRawZero M 6 7 8 1 0)
  change M.Rel G.carrier (M.power G.carrier) r (fun x A => ∀ y, M.mem y A ↔ M.mem y G.carrier ∧
    RawZero M M.omega M.empty d x y) at R
  obtain ⟨c,C,a⟩ := select R (fun x _ => by
    obtain ⟨A,p⟩ := M.cut G.carrier (push M.omega (push M.empty (push d (M.env x))))
      (fun s => RawZero M (s 1) (s 2) (s 3) (s 4) (s 0)) (dRawZero M 1 2 3 4 0)
    exact ⟨A,(M.laws.power_spec _ _).mpr (fun _ h => ((p _).mp h).1),p⟩)
  obtain ⟨s,S⟩ := M.relate (M.power G.carrier) G.carrier (M.env G.id)
    (fun s => ∀ z, M.mem z (s 0) → M.mem (s 1) (s 0)) (by sets16410)
  change M.Rel (M.power G.carrier) G.carrier s (fun A x => ∀ z, M.mem z A → M.mem x A) at S
  obtain ⟨g,F,b⟩ := select S (fun A hA => by
    by_cases ne : ∃ z, M.mem z A
    · obtain ⟨z,hz⟩ := ne
      exact ⟨z,(M.laws.power_spec _ _).mp hA _ hz,fun _ _ => hz⟩
    exact ⟨_,G.unit_mem,fun z hz => (ne ⟨z,hz⟩).elim⟩)
  obtain ⟨f,p,h⟩ := graph_compose C F
  have read (x) (hx : M.mem x G.carrier) (y) :
      M.mem y (M.app c x) ↔ M.mem y G.carrier ∧ ZeroDist d x y := by
    rw [a _ hx,raw_zero_iff]
  refine ⟨f,p,?_,?_⟩
  · intro x hx
    rw [h _ hx]
    exact ((read _ hx _).mp (b _ (C.2 _ hx).1 _ ((read _ hx _).mpr ⟨hx,D.diag _ hx⟩))).2
  intro x y hx hy xy
  rw [h _ hx,h _ hy]
  apply congrArg (M.app g)
  apply M.laws.ext
  intro z
  rw [read _ hx,read _ hy]
  exact ⟨fun ⟨hz,xz⟩ => ⟨hz,zero_trans D hy hx hz (zero_symm D hx hy xy) xz⟩,
    fun ⟨hz,yz⟩ => ⟨hz,zero_trans D hx hy hz xy yz⟩⟩

variable {f : M.obj}

theorem SectionZero.inout (S : SectionZero G d f) (hx : M.mem x G.carrier) :
    M.app f (M.app f x) = M.app f x :=
  (S.same _ _ hx (S.map.2 _ hx).1 (S.near _ hx)).symm

theorem SectionZero.prod (S : SectionZero G d f) (D : MetricCuts G d)
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
    M.app f (G.prod (M.app f x) (M.app f y)) = M.app f (G.prod x y) := by
  symm
  have a := (S.map.2 _ hx).1
  have b := (S.map.2 _ hy).1
  apply S.same _ _ (product_mem G hx hy) (product_mem G a b)
  intro q
  obtain ⟨t,_,sum,le⟩ := tiny q
  exact mul_control D hx hy a b sum le (S.near _ hx t) (S.near _ hy t)

end IU16410.DouchaMixed
