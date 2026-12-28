import IU13BNativeMSOrdinalPowerUnique

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
namespace IU13B1.Large
variable {M : ZFCModel.{0}}

def NativeMeasureGraphLt (M : ZFCModel.{0}) (U f g : M.obj) : Prop :=
  ∃ A, M.mem A U ∧ ∀ a, M.mem a A →
    ∃ x y, M.atPair f a x ∧ M.atPair g a y ∧ M.mem x y

def NativeMeasureGraphEq (M : ZFCModel.{0}) (U f g : M.obj) : Prop :=
  ∃ A, M.mem A U ∧ ∀ a, M.mem a A →
    ∃ x, M.atPair f a x ∧ M.atPair g a x

theorem native_measure_graph_lt_exact {B U α f g : M.obj}
    (sc : ∀ A, M.mem A U → M.sub A B) (fm : M.Map f B α) (gm : M.Map g B α) :
    NativeMeasureGraphLt M U f g ↔ MeasureLess M U f g := by
  constructor
  · rintro ⟨A,a,p⟩
    refine ⟨A,a,fun t ht => ?_⟩
    obtain ⟨x,y,fx,gy,xy⟩ := p _ ht
    exact (map_at fm fx).symm ▸ (map_at gm gy).symm ▸ xy
  · rintro ⟨A,a,p⟩
    exact ⟨A,a,fun t ht => ⟨_,_,(fm.2 _ (sc _ a _ ht)).2,(gm.2 _ (sc _ a _ ht)).2,p _ ht⟩⟩

theorem native_measure_graph_eq_exact {B U α f g : M.obj}
    (sc : ∀ A, M.mem A U → M.sub A B) (fm : M.Map f B α) (gm : M.Map g B α) :
    NativeMeasureGraphEq M U f g ↔ MeasureEq M U f g := by
  constructor
  · rintro ⟨A,a,p⟩
    refine ⟨A,a,fun t ht => ?_⟩
    obtain ⟨x,fx,gy⟩ := p _ ht
    exact (map_at fm fx).trans (map_at gm gy).symm
  · rintro ⟨A,a,p⟩
    refine ⟨A,a,fun t ht => ?_⟩
    have e := p t ht
    exact ⟨M.app f t,(fm.2 _ (sc _ a _ ht)).2,e.symm ▸ (gm.2 _ (sc _ a _ ht)).2⟩

/-- Literal graph readback syntax of the canonical ordinal power. -/
def NativeOrdinalPowerRecord (M : ZFCModel.{0}) (B U α F T L : M.obj) : Prop :=
  (∀ f, M.mem f F ↔ M.Map f B α) ∧ M.Ordinal T ∧ M.Map L F T ∧
  (∀ y, M.mem y T → ∃ f, M.mem f F ∧ M.atPair L f y) ∧
  (∀ f g x y, M.atPair L f x → M.atPair L g y →
    (M.mem x y ↔ NativeMeasureGraphLt M U f g) ∧
    (x = y ↔ NativeMeasureGraphEq M U f g))

theorem native_ordinal_power_record_exact {B U α F T L : M.obj}
    (sc : ∀ A, M.mem A U → M.sub A B) :
    NativeOrdinalPowerRecord M B U α F T L ↔ OrdPowerPresentation M B U α F T L := by
  constructor
  · rintro ⟨q,o,m,on,r⟩
    refine ⟨q,o,m,?_,?_,?_⟩
    · intro y hy
      obtain ⟨f,ff,e⟩ := on _ hy
      exact ⟨f,ff,map_at m e⟩
    · intro f g ff gf
      exact (r _ _ _ _ (m.2 _ ff).2 (m.2 _ gf).2).1.trans
        (native_measure_graph_lt_exact sc ((q _).mp ff) ((q _).mp gf))
    · intro f g ff gf
      exact (r _ _ _ _ (m.2 _ ff).2 (m.2 _ gf).2).2.trans
        (native_measure_graph_eq_exact sc ((q _).mp ff) ((q _).mp gf))
  · intro h
    refine ⟨h.maps,h.ordinal,h.rank,?_,?_⟩
    · intro y hy
      obtain ⟨f,ff,e⟩ := h.onto _ hy
      exact ⟨f,ff,e ▸ (h.rank.2 _ ff).2⟩
    intro f g x y fx gy
    have ff := (pair_domain h.rank fx).1
    have gf := (pair_domain h.rank gy).1
    rw [←map_at h.rank fx,←map_at h.rank gy]
    exact ⟨(h.less _ _ ff gf).trans
      (native_measure_graph_lt_exact sc ((h.maps _).mp ff) ((h.maps _).mp gf)).symm,
      (h.equal _ _ ff gf).trans
      (native_measure_graph_eq_exact sc ((h.maps _).mp ff) ((h.maps _).mp gf)).symm⟩

def NativeOrdinalPowerPack (M : ZFCModel.{0}) (B U α p : M.obj) : Prop :=
  ∃ F T L q, q = M.ordered T L ∧ p = M.ordered F q ∧ NativeOrdinalPowerRecord M B U α F T L

theorem native_ordinal_power_record_definable (M : ZFCModel.{0}) (b u a f t l : Nat) :
    M.D (fun s => NativeOrdinalPowerRecord M (s b) (s u) (s a) (s f) (s t) (s l)) := by
  unfold NativeOrdinalPowerRecord NativeMeasureGraphLt NativeMeasureGraphEq Sets.Ordinal Sets.isTrans
  sets16410

theorem native_ordinal_power_pack_definable (M : ZFCModel.{0}) (b u a p : Nat) :
    M.D (fun s => NativeOrdinalPowerPack M (s b) (s u) (s a) (s p)) := by
  unfold NativeOrdinalPowerPack
  apply D.some
  apply D.some
  apply D.some
  apply D.some
  exact (D.orderedEq M 0 2 1).both ((D.orderedEq M (p+4) 3 0).both
    (native_ordinal_power_record_definable M (b+4) (u+4) (a+4) 3 2 1))

theorem native_ordinal_power_pack_unique {B U α p q : M.obj}
    (scope : ∀ A, M.mem A U → M.sub A B)
    (a : NativeOrdinalPowerPack M B U α p)
    (b : NativeOrdinalPowerPack M B U α q) : p = q := by
  obtain ⟨F,T,L,v,rfl,rfl,x⟩ := a
  obtain ⟨F',T',L',v',rfl,rfl,y⟩ := b
  obtain ⟨rfl,rfl,rfl⟩ := native_ordinal_power_presentation_unique
    ((native_ordinal_power_record_exact scope).mp x)
    ((native_ordinal_power_record_exact scope).mp y)
  rfl

end IU13B1.Large
