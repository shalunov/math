import IU4101FirstAddressRanks
import IU4101ThirdPrefixCircuit

open IU16410 IU823FO IU4101ADRecoding IU4101PhysicalTopology IU4101NumericBorel IU4101SignedBasis
open IU4101ThirdPrefixNames IU4101ThirdPrefixCircuit IU4101ChartLift Classical
noncomputable section
namespace IU4101SemanticSuccessor
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {C R : M.obj}
set_option maxHeartbeats 22000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

/-- An actual internal valued raw coordinate family. Different numerical
    occurrences can have the same value. The range cap and model expression
    are witnesses, not any external Borel or comparison assumption. -/
structure ValueBank (M : Model.{u}) where
  cap : M.obj
  value : M.obj → N M → M.obj
  bounded : ∀ x k, M.mem (value x k) cap
  internal : ∀ {Γ : Type u} {A : Ctx M Γ} {x : Γ → M.obj} {k : Γ → N M},
    V A x → Num A k → V A (fun u => value (x u) (k u))

def Picks (b : ValueBank M) (x a y : M.obj) :=
  ∃ k : N M, M.mem k.v a ∧ y = b.value x k

theorem picks_code (b : ValueBank M) {x a y : Γ → M.obj} (dx : V A x) (da : V A a) (dy : V A y) :
    IU823FO.D A (fun u => Picks b (x u) (a u) (y u)) := by
  apply IU823FO.D.exN
  let k := Num.norm (V.last A)
  exact (k.v.mem da.up).and (dy.up.eq (b.internal dx.up k))

def selected (b : ValueBank M) (x a : M.obj) :=
  IU311Internal.cut M b.cap (Picks b x a)

theorem selected_code (b : ValueBank M) {x a : Γ → M.obj} (dx : V A x) (da : V A a) :
    V A (fun t => selected b (x t) (a t)) :=
  IU311Internal.vCut (V.const b.cap) (picks_code b dx.up da.up (V.last A))

theorem selected_membership (b : ValueBank M) (x a y : M.obj) :
    M.mem y (selected b x a) ↔ Picks b x a y := by
  unfold selected
  rw [IU311Internal.mem_cut _ (picks_code b (V.const x) (V.const a) (V.root M))]
  refine ⟨And.right,?_⟩
  intro e
  obtain ⟨k,km,eq⟩ := e
  exact ⟨eq.symm ▸ b.bounded x k,⟨k,km,eq⟩⟩

def successor (b : ValueBank M) (j : M.obj) : ValueBank M where
  cap := M.power b.cap
  value := fun x k => selected b x (read M (read M x j) k.v)
  bounded := fun x k => (M.power_spec _ _).mpr (fun y hy => by
    obtain ⟨a,_,rfl⟩ := (selected_membership b x (read M (read M x j) k.v) y).mp hy
    exact b.bounded x a)
  internal := fun dx dk => selected_code b dx ((dx.rd (V.const j)).rd dk.v)

def EqAt (b : ValueBank M) (x : M.obj) (q : N M) := b.value x (lo q) = b.value x (hi q)

def Hits (b : ValueBank M) (j : M.obj) (x : M.obj) (q : N M) :=
  M.mem (b.value x (hi q)) ((successor b j).value x (lo q))

theorem membership_presented (P : RawPlan M) (basis : Refined P C R)
    (b : ValueBank M) (eq : Presented R P.X (EqAt b))
    {i j : M.obj} (ja : M.mem j P.a) (sj : IU4102.succ i j) :
    Presented R P.X (Hits b j) := by
  let u (a : N M) := cp (lo (lo a)) (hi a)
  let e (a : N M) := cp (hi (lo a)) (hi a)
  have bit := (actual_raw_mask_bits P basis ja sj).pull (f:=u) (fun d => d.lo.lo.cp d.hi)
  have same := eq.pull (f:=e) (fun d => d.lo.hi.cp d.hi)
  refine ((bit.and same).exists_where (Rel:=fun q a => q = lo a) (fun q a => q.eq a.lo)).congr (fun x _ q => ?_)
  unfold Hits successor
  change _ ↔ M.mem (b.value x (hi q)) (selected b x (read M (read M x j) (lo q).v))
  rw [selected_membership]
  constructor
  · rintro ⟨a,rfl,read,got⟩
    exact ⟨hi a,by simpa only [FirstBit,u,lo_cp,hi_cp] using read,by simpa [EqAt,e] using got⟩
  · rintro ⟨k,read,equal⟩
    refine ⟨cp q k,(lo_cp _ _).symm,?_⟩
    simpa only [FirstBit,u,EqAt,e,lo_cp,hi_cp] using And.intro read equal

/-- A uniform actual Borel compiler for the next successor's semantic
    selected-name equality, parameterized by the preceding actual equality
    code. The theorem builds the next model-founded evaluator explicitly. -/
theorem equality_presented (P : RawPlan M) (basis : Refined P C R)
    (b : ValueBank M) (eq : Presented R P.X (EqAt b))
    {i j : M.obj} (ja : M.mem j P.a) (sj : IU4102.succ i j) :
    Presented R P.X (EqAt (successor b j)) := by
  have mb := membership_presented P basis b eq ja sj
  have l := mb.pull (f:=fun u => cp (lo (lo u)) (hi u)) (fun d => d.lo.lo.cp d.hi)
  have r := mb.pull (f:=fun u => cp (hi (lo u)) (hi u)) (fun d => d.lo.hi.cp d.hi)
  have same := (l.neg.or r).and (r.neg.or l)
  refine (same.all_where (Rel:=fun q u => q = lo u) (fun q u => q.eq u.lo)).congr (fun x _ q => ?_)
  constructor
  · intro h
    have reads (d : N M) : Hits b j x (cp (lo q) d) ↔ Hits b j x (cp (hi q) d) := by
      have c := h (cp q d) (lo_cp _ _).symm
      simp only [lo_cp,hi_cp] at c
      exact ⟨fun ha => c.1.resolve_left (fun n => n ha),fun hb => c.2.resolve_left (fun n => n hb)⟩
    unfold EqAt successor
    change selected b x (read M (read M x j) (lo q).v) = selected b x (read M (read M x j) (hi q).v)
    apply M.ext
    intro v
    repeat rw [selected_membership]
    unfold Picks
    have side {a b' : N M} (h : ∀ k, Hits b j x (cp a k) → Hits b j x (cp b' k)) :
        (∃ k : N M, M.mem k.v (read M (read M x j) a.v) ∧ v = b.value x k) →
        ∃ k : N M, M.mem k.v (read M (read M x j) b'.v) ∧ v = b.value x k := by
      rintro ⟨k,mem,rfl⟩
      have q₁ := (selected_membership b x (read M (read M x j) a.v) (b.value x k)).mpr ⟨k,mem,rfl⟩
      have q₂ := h k (by simpa [Hits,successor] using q₁)
      exact (selected_membership b x (read M (read M x j) b'.v) (b.value x k)).mp (by
        simpa [Hits,successor] using q₂)
    exact ⟨side (fun k => (reads k).mp),side (fun k => (reads k).mpr)⟩
  · rintro h u rfl
    simp only [Hits,lo_cp,hi_cp]
    exact ⟨or_iff_not_imp_left.mpr (fun zh => h ▸ not_not.mp zh),
      or_iff_not_imp_left.mpr (fun zh => h.symm ▸ not_not.mp zh)⟩

def initialTwo (z i j : M.obj) : ValueBank M where
  cap := M.power (M.power (IU311Internal.Cantor M))
  value := fun x k => SelectedFirst z i x (read M (read M x j) k.v)
  bounded := fun x k => (M.power_spec _ _).mpr (fun y hy => by
    unfold SelectedFirst at hy
    exact ((IU311Internal.mem_cut _ (picks_first_code (V.const z) (V.const i) (V.const x)
      (V.const (read M (read M x j) k.v)) (V.root M)) y).mp hy).1)
  internal := fun dx dk => selected_first_code (V.const z) (V.const i) dx ((dx.rd (V.const j)).rd dk.v)

theorem actual_third_raw_value_equality (P : RawPlan M) (basis : Refined P C R)
    {z i j r : M.obj} (za : M.mem z P.a) (ia : M.mem i P.a) (ja : M.mem j P.a) (ra : M.mem r P.a)
    (zv : IU4102.void z) (si : IU4102.succ z i) (sj : IU4102.succ i j) (sr : IU4102.succ j r) :
    Presented R P.X (EqAt (successor (initialTwo z i j) r)) :=
  equality_presented P basis (initialTwo z i j) (actual_second_mask_equality P basis za ia ja zv si sj) ra sr

end IU4101SemanticSuccessor
