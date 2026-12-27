import IU8101Approximation

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace ProductSpace
variable {B : ProductSpace M} {x y z : M.obj} {a b c n m : N M} {P Q : M.obj → Prop}
variable {I J U H K x' y' : M.obj}

def block (B : ProductSpace M) (I : M.obj) : ProductSpace M := { B with I := I }

/-- Split a possibly finite product into its two complementary parts. -/
structure Divides (B : ProductSpace M) (I J : M.obj) : Prop where
  valid : B.Valid
  sub : M.sub I B.I
  right : ∀ i, M.mem i J ↔ M.mem i B.I ∧ ¬ M.mem i I

def merge (B : ProductSpace M) (I x y : M.obj) :=
  rest M B.I (patch M I y x)

theorem mergeV (B : ProductSpace M) (I : M.obj) {u v : Γ → M.obj}
    (h : V A u) (k : V A v) : V A (fun z => B.merge I (u z) (v z)) :=
  restV (V.const _) (patchV _ h k)

namespace Divides
variable (s : B.Divides I J)
include s
theorem other : M.sub J B.I := fun i h => ((s.right i).mp h).1
theorem first : (B.block I).Valid := ⟨fun i h => s.valid.1 _ (s.sub i h),s.valid.2⟩
theorem second : (B.block J).Valid := ⟨fun i h => s.valid.1 _ (s.other i h),s.valid.2⟩
theorem symm : B.Divides J I := by
  refine ⟨s.valid,s.other,fun i => ?_⟩
  rw [s.right]
  exact ⟨fun h => ⟨s.sub _ h,fun k => k.2 h⟩,fun h => not_not.mp fun k => h.2 ⟨h.1,k⟩⟩

theorem merge_spec (x y i : M.obj) (hi : M.mem i B.I) :
    read M (B.merge I x y) i = if M.mem i I then read M x i else read M y i :=
  ((rest_spec _ _ _).2 i hi).trans ((patch_spec _ _ _ _).2 i (s.valid.1 _ hi))

theorem pair (hx : M.mem x (B.block I).Y) (hy : M.mem y (B.block J).Y) :
    M.mem (B.merge I x y) B.Y := by
  refine (mem_part _ _ _ _).mpr ⟨(rest_spec _ _ _).1,fun i hi => ?_⟩
  rw [s.merge_spec _ _ i hi]
  by_cases h : M.mem i I
  · rw [ite_eq_left h]
    exact ((mem_part _ _ _ _).mp hx).2 i h
  rw [ite_eq_right h]
  exact ((mem_part _ _ _ _).mp hy).2 i ((s.right _).mpr ⟨hi,h⟩)

theorem recover (hx : M.mem x (B.block I).Y) (hy : M.mem y (B.block J).Y) :
    rest M I (B.merge I x y) = x ∧ rest M J (B.merge I x y) = y := by
  constructor
  · apply On.ext (rest_spec _ _ _).1 ((mem_part _ _ _ _).mp hx).1
    intro i hi
    change M.mem i I at hi
    change read M (rest M I (B.merge I x y)) i = read M x i
    rw [(rest_spec _ _ _).2 i hi,s.merge_spec _ _ i (s.sub i hi),ite_eq_left hi]
  apply On.ext (rest_spec _ _ _).1 ((mem_part _ _ _ _).mp hy).1
  intro i hi
  rw [(rest_spec _ _ _).2 i hi,s.merge_spec _ _ i (s.other i hi),
    ite_eq_right ((s.right _).mp hi).2]

theorem assemble (hz : M.mem z B.Y) : B.merge I (rest M I z) (rest M J z) = z := by
  apply On.ext (rest_spec _ _ _).1 ((mem_part _ _ _ _).mp hz).1
  intro i hi
  change read M (B.merge _ _ _) i = _
  rw [s.merge_spec _ _ i hi]
  by_cases h : M.mem i I
  · rw [ite_eq_left h,(rest_spec _ _ _).2 i h]
  rw [ite_eq_right h,(rest_spec _ _ _).2 i ((s.right i).mpr ⟨hi,h⟩)]

theorem near (e : (B.block I).Near n x x') (f : (B.block J).Near n y y') :
    B.Near n (B.merge I x y) (B.merge I x' y') := by
  intro i hi l
  rw [s.merge_spec _ _ _ hi,s.merge_spec _ _ _ hi]
  by_cases k : M.mem i.v I
  · rw [ite_eq_left k,ite_eq_left k]
    exact e i k l
  rw [ite_eq_right k,ite_eq_right k]
  exact f i ((s.right _).mpr ⟨hi,k⟩) l

theorem restrict_near (h : B.Near n x y) :
    (B.block I).Near n (rest M I x) (rest M I y) := by
  intro i hi l
  change M.mem i.v I at hi
  rw [(rest_spec _ _ _).2 i.v hi,(rest_spec _ _ _).2 i.v hi]
  exact h i (s.sub _ hi) l

theorem preimage (o : (B.block I).Open P) : B.Open (fun z => P (rest M I z)) := by
  intro z hz l
  obtain ⟨k,t⟩ := o _ (rest_mem s.sub hz) l
  exact ⟨k,fun u hu v => t _ (rest_mem s.sub hu) (s.restrict_near v)⟩

theorem section_open (o : B.Open P) (hx : M.mem x (B.block I).Y) :
    (B.block J).Open (fun y => P (B.merge I x y)) := by
  intro y hy l
  obtain ⟨k,t⟩ := o _ (s.pair hx hy) l
  exact ⟨k,fun u hu v => t _ (s.pair hx hu) (s.near (s.first.diag hx k) v)⟩

theorem project_open (o : B.Open P) (a : N M) :
    (B.block I).Open (fun x => ∃ y, M.mem y (B.block J).Y ∧
      (B.block J).Ball a y ∧ P (B.merge I x y)) := by
  rintro x hx ⟨y,hy,l,e⟩
  obtain ⟨k,t⟩ := o _ (s.pair hx hy) e
  exact ⟨k,fun u hu v => ⟨y,hy,l,t _ (s.pair hu hy) (s.near v (s.second.diag hy k))⟩⟩

theorem rectangle (o : B.Open P) (hz : M.mem z B.Y) (u : P z) :
    ∃ a b : N M, (B.block I).Ball a (rest M I z) ∧ (B.block J).Ball b (rest M J z) ∧
      ∀ x y, M.mem x (B.block I).Y → M.mem y (B.block J).Y →
        (B.block I).Ball a x → (B.block J).Ball b y → P (B.merge I x y) := by
  obtain ⟨k,t⟩ := o z hz u
  have hx : M.mem (rest M I z) (B.block I).Y := rest_mem s.sub hz
  have hy : M.mem (rest M J z) (B.block J).Y := rest_mem s.other hz
  obtain ⟨a,l,r⟩ := (s.first.near_open hx k).basis s.first hx (s.first.diag hx _)
  obtain ⟨b,j,w⟩ := (s.second.near_open hy k).basis s.second hy (s.second.diag hy _)
  refine ⟨a,b,l,j,fun x y u v g f => t _ (s.pair u v) ?_⟩
  have e := s.near (r x u g) (w y v f)
  rwa [s.assemble hz] at e

end Divides
end ProductSpace
end IU8101.FO
