import Dyadic224
open IU16410 IU823FO
noncomputable section
namespace IU224
universe u
open Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 2500
variable {M : Model.{u}}

open IU863

def sample (M : Model.{u}) (I G a r : M.obj) := orbit M I G (draw M I a r)

def pull (M : Model.{u}) (I G a E : M.obj) :=
  onSet M (rawSpace M I) fun r => M.mem (sample M I G a r) E

def dist (M : Model.{u}) (I G a e : M.obj) :=
  onSet M (M.power (orbits M I G)) fun E => M.mem (pull M I G a E) (conull M I e)

def slice (M : Model.{u}) (X B t : M.obj) := onSet M X (M.atPair B t)

def large (M : Model.{u}) (T X L B : M.obj) :=
  onSet M T fun t => M.mem (slice M X B t) L

def tensor (M : Model.{u}) (T U X L : M.obj) :=
  onSet M (M.power (Cross M T X)) fun B => M.mem (large M T X L B) U

def push (M : Model.{u}) (X Y f L : M.obj) :=
  onSet M (M.power Y) fun E => M.mem (inverse M X f E) L

def Exact (M : Model.{u}) (I G a e J H b d T U f : M.obj) :=
  push M (Cross M T (orbits M I G)) (orbits M J H) f
    (tensor M T U (orbits M I G) (dist M I G a e)) = dist M J H b d

variable [Logic M] {Γ : Type u} {A : Ctx M Γ}

theorem pullV (I G a : M.obj) {E : Γ → M.obj} (h : V A E) :
    V A (fun u => pull M I G a (E u)) := by
  unfold pull; apply setV; apply Logic.mem
  · unfold sample; apply orbitV; apply drawV; code224
  code224

theorem pull_read (I G a E r : M.obj) : M.mem r (pull M I G a E) ↔
    M.mem r (rawSpace M I) ∧ M.mem (sample M I G a r) E :=
  on_iff _ (Logic.mem (orbitV I G (drawV I a Logic.root)) (Logic.fixed E)) _

theorem sliceV (X : M.obj) {B t : Γ → M.obj} (b : V A B) (h : V A t) :
    V A (fun u => slice M X (B u) (t u)) := by
  unfold slice; apply setV; unfold Sets.atPair; code224

theorem slice_mem (X B t o : M.obj) :
    M.mem o (slice M X B t) ↔ M.mem o X ∧ M.atPair B t o :=
  on_iff _ (p:=M.atPair B t) (by unfold Sets.atPair; code224) _

theorem large_mem (T X L B t : M.obj) :
    M.mem t (large M T X L B) ↔ M.mem t T ∧ M.mem (slice M X B t) L :=
  on_iff _ (Logic.mem (sliceV X (Logic.fixed B) Logic.root) (Logic.fixed L)) _

theorem tensor_mem (T U X L B : M.obj) :
    M.mem B (tensor M T U X L) ↔ M.sub B (Cross M T X) ∧ M.mem (large M T X L B) U := by
  have h : V (base M) (large M T X L) := by
    unfold large; apply setV; apply Logic.mem; apply sliceV <;> code224
    exact Logic.fixed _
  rw [tensor,on_iff _ (Logic.mem h (Logic.fixed U)),M.power_spec]

theorem push_mem (X Y f L E : M.obj) : M.mem E (push M X Y f L) ↔
    M.sub E Y ∧ M.mem (inverse M X f E) L := by
  have h : V (base M) (inverse M X f) := by unfold inverse; apply setV; code224
  rw [push,on_iff _ (Logic.mem h (Logic.fixed L)),M.power_spec]

variable [Dyadic M]
theorem dist_mem (I G a e E : M.obj) : M.mem E (dist M I G a e) ↔
    M.sub E (orbits M I G) ∧ AE (fun r : Real M => M.mem (sample M I G a (rows M I e r.v)) E) := by
  rw [dist,on_iff _ (Logic.mem (pullV I G a Logic.root) (Logic.fixed (conull M I e))),
    M.power_spec,conull_mem (I:=I) (fun r hr => ((pull_read _ _ _ _ _).mp hr).1)]
  simp only [pull_read,rawSpace,maps_iff,rows_maps,true_and]

variable [Computation M]
theorem product_read {I a T U : M.obj} (ha : Maps M I (M.power M.omega) a)
    (G e f E : M.obj) (_u : UF M T U) :
    M.mem (inverse M (Cross M T (orbits M I G)) f E)
      (tensor M T U (orbits M I G) (dist M I G a e)) ↔
    ∃ C, M.mem C U ∧ ∀ t, M.mem t C ↔ M.mem t T ∧
      AE (fun r : Real M => M.mem (out M I G a f t (rows M I e r.v)) E) := by
  let X := orbits M I G
  let B := inverse M (Cross M T X) f E
  let L := large M T X (dist M I G a e) B
  have sub : M.sub B (Cross M T X) := fun t ht => ((inv_mem _ _ _ _).mp ht).1
  rw [tensor_mem,and_iff_right sub]
  have h (t) : M.mem t L ↔ M.mem t T ∧
      AE (fun r : Real M => M.mem (out M I G a f t (rows M I e r.v)) E) := by
    unfold L; rw [large_mem]
    apply and_congr_right; intro ht
    rw [dist_mem,and_iff_right (show M.sub (slice M X B t) X from
      fun z hz => ((slice_mem _ _ _ _).mp hz).1)]
    apply iff_of_eq; apply congrArg (AE (M:=M)); funext r; apply propext
    have q : M.mem (sample M I G a (rows M I e r.v)) X :=
      (orbits_mem _ _ _).mpr ⟨_,draw_maps a _ ha (rows_maps _ _ _),rfl⟩
    rw [slice_mem,and_iff_right q,Sets.atPair]
    have z := (cross_mem T X _ _).mpr ⟨ht,q⟩
    exact (inv_mem _ _ _ _).trans (and_iff_right z)
  exact ⟨fun w => ⟨L,w,h⟩,fun ⟨C,v,g⟩ => show M.mem L U from
    (M.ext C L fun t => (g t).trans (h t).symm) ▸ v⟩

theorem all_events {I a T U : M.obj} (ha : Maps M I (M.power M.omega) a)
    (G e J H b d f : M.obj) (u : UF M T U) :
    Exact M I G a e J H b d T U f ↔ ∀ E, M.sub E (orbits M J H) →
      (AE (fun r : Real M => M.mem (sample M J H b (rows M J d r.v)) E) ↔
        ∃ C, M.mem C U ∧ ∀ t, M.mem t C ↔ M.mem t T ∧
          AE (fun r : Real M => M.mem (out M I G a f t (rows M I e r.v)) E)) := by
  unfold Exact
  constructor
  · intro h E he
    rw [← product_read ha G e f E u,← and_iff_right he (b:=M.mem _ _),← push_mem,h,dist_mem,
      and_iff_right he]
  intro h; apply M.ext; intro E
  rw [push_mem,dist_mem,product_read ha G e f E u]
  exact and_congr_right fun he => (h E he).symm

end IU224
