import CauchyOps16410
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 40000000
set_option maxRecDepth 15000
namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {G H : GroupCode M}
variable {Q d e u v w x y z : M.obj}

structure NetGroup (G C : GroupCode M) (d Q : M.obj) : Prop where
  codes : M.Product M.omega M.omega Q
  read : ∀ u, M.mem u C.carrier ↔ CauchyR G d Q u
  mul : ∀ u v, M.mem u C.carrier → M.mem v C.carrier → ∀ i, M.mem i Q →
    M.app (C.prod u v) i = G.prod (M.app u i) (M.app v i)
  unit : ∀ i, M.mem i Q → M.app C.id i = G.id

theorem net_group (D : MetricCuts G d) (P : M.Product M.omega M.omega Q) :
    ∃ C : GroupCode M, NetGroup G C d Q := by
  obtain ⟨A,R⟩ := cauchy_space G d P
  obtain ⟨B,b⟩ := M.cartesian A A
  obtain ⟨r,p⟩ := M.relate B A (push Q (M.env G.mul)) (fun s =>
    ∃ u v, s 0 = M.ordered u v ∧ ∀ i x y z, M.mem i (s 2) → M.atPair u i x →
      M.atPair v i y → M.atPair (s 1) i z → MulValues M (s 3) x y z)
    (by unfold MulValues; sets16410)
  change M.Rel B A r (fun t w => ∃ u v, t = M.ordered u v ∧ ∀ i x y z, M.mem i Q →
    M.atPair u i x → M.atPair v i y → M.atPair w i z → MulValues M G.mul x y z) at p
  have map (a) (ha : M.mem a A) := ((R _).mp ha).1
  obtain ⟨m,J,k⟩ := select p (fun t ht => by
    obtain ⟨u,v,hu,hv,rfl⟩ := (b _).mp ht
    obtain ⟨w,W,z⟩ := net_prod D P ((R _).mp hu) ((R _).mp hv)
    refine ⟨w,(R _).mpr W,u,v,rfl,?_⟩
    intro i x y l hi ux vy wl
    rw [← map_at W.1 wl,← map_at (map _ hu) ux,← map_at (map _ hv) vy,z _ hi]
    exact (mul_values_iff G ((map _ hu).2 _ hi).1 ((map _ hv).2 _ hi).1).mpr rfl)
  have mm {u v} (hu : M.mem u A) (hv : M.mem v A) : M.mem (M.productAt m u v) A :=
    (J.2 _ ((b _).mpr ⟨_,_,hu,hv,rfl⟩)).1
  have mul (u v) (hu : M.mem u A) (hv : M.mem v A) (i) (hi : M.mem i Q) :
      M.app (M.productAt m u v) i = G.prod (M.app u i) (M.app v i) := by
    obtain ⟨_,_,eq,h⟩ := k _ ((b _).mpr ⟨_,_,hu,hv,rfl⟩)
    obtain ⟨rfl,rfl⟩ := ordered_inj eq
    have a := (map _ hu).2 _ hi
    have c := (map _ hv).2 _ hi
    exact ((mul_values_iff G a.1 c.1).mp (h _ _ _ _ hi a.2 c.2 ((map _ (mm hu hv)).2 _ hi).2)).symm
  obtain ⟨l,f⟩ := M.relate A A (push Q (M.env G.inv)) (fun s =>
    ∀ i x y, M.mem i (s 2) → M.atPair (s 0) i x → M.atPair (s 1) i y → M.atPair (s 3) x y)
    (by sets16410)
  change M.Rel A A l (fun u v => ∀ i x y, M.mem i Q → M.atPair u i x →
    M.atPair v i y → M.atPair G.inv x y) at f
  obtain ⟨h,H,g⟩ := select f (fun u hu => by
    obtain ⟨v,V,z⟩ := net_inv D P ((R _).mp hu)
    refine ⟨v,(R _).mpr V,?_⟩
    intro i x y hi ux vy
    rw [← map_at V.1 vy,← map_at (map _ hu) ux,z _ hi]
    exact (G.unary.2 _ ((map _ hu).2 _ hi).1).2)
  have im {u} (hu : M.mem u A) := (H.2 _ hu).1
  have inv (u) (hu : M.mem u A) (i) (hi : M.mem i Q) :
      M.app (M.app h u) i = G.inverse (M.app u i) :=
    (map_at G.unary (g u hu _ _ _ hi ((map _ hu).2 _ hi).2 ((map _ (im hu)).2 _ hi).2)).symm
  obtain ⟨a,ha,unit⟩ := net_const D P G.unit_mem
  have am := (R _).mpr ha
  refine ⟨⟨A,m,a,h,am,⟨B,b,J⟩,H,?_,?_,?_⟩,⟨P,R,mul,unit⟩⟩
  · intro u v w hu hv hw
    apply M.map_ext (map _ (mm (mm hu hv) hw)) (map _ (mm hu (mm hv hw)))
    intro i hi
    rw [mul _ _ (mm hu hv) hw _ hi,mul _ _ hu (mm hv hw) _ hi,mul _ _ hu hv _ hi,mul _ _ hv hw _ hi]
    exact G.assoc _ _ _ ((map _ hu).2 _ hi).1 ((map _ hv).2 _ hi).1 ((map _ hw).2 _ hi).1
  · intro u hu
    constructor
    · apply M.map_ext (map _ (mm am hu)) (map _ hu)
      intro i hi
      rw [mul _ _ am hu _ hi,unit _ hi]
      exact (G.unit_law _ ((map _ hu).2 _ hi).1).1
    apply M.map_ext (map _ (mm hu am)) (map _ hu)
    intro i hi
    rw [mul _ _ hu am _ hi,unit _ hi]
    exact (G.unit_law _ ((map _ hu).2 _ hi).1).2
  intro u hu
  constructor
  · apply M.map_ext (map _ (mm (im hu) hu)) ha.1
    intro i hi
    rw [mul _ _ (im hu) hu _ hi,inv _ hu _ hi,unit _ hi]
    exact (G.inv_law _ ((map _ hu).2 _ hi).1).1
  apply M.map_ext (map _ (mm hu (im hu))) ha.1
  intro i hi
  rw [mul _ _ hu (im hu) _ hi,inv _ hu _ hi,unit _ hi]
  exact (G.inv_law _ ((map _ hu).2 _ hi).1).2

end IU16410.DouchaMixed
