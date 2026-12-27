import IU4101LimitMessages
import IU4101LookupBank

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101TwoSortStage IU4101ActualRankQueries IU4101RawPayload
open IU4101LimitMarkerDigits IU4101LimitLocation IU4101LookupBank IU4102.Native Classical
noncomputable section
namespace IU4101SafeRungCutoff
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 63000000
set_option maxRecDepth 16000

/-- Strictness on the literal original ladder, including its identity
branch at omega, rather than strictness of its external indices. -/
theorem rung_increasing {P : RawPlan M} {L : M.obj}
    (lad : IU4102.ladder M.omega P.a L) {C E Q W T A₀ G K M' B F' SS Y p : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r)) {i j : N M} (lt : i < j) :
    M.mem (rung L (rank P.I r) i) (rung L (rank P.I r) j) := by
  let u := rank P.I r
  let slots := diagram.toFixedBank.toFixedHardware.layout.omegaSlots u (active_mem ar) lr
  obtain ⟨x,g,ug,gx⟩ := (slots i.v).mpr i.ok
  obtain ⟨y,f,uf,fy⟩ := (slots j.v).mpr j.ok
  have e := IU4103.unique lad.1 ug uf
  have gy : IU4102.val g j.v y := e.symm ▸ fy
  rw [rung_read lad ⟨g,ug,gx⟩,rung_read lad ⟨g,ug,gy⟩]
  rcases lad.2 u g ug with atId|⟨_,incr,_⟩
  · have equivalent (n z : M.obj) (nz : IU4102.val g n z) : z = n :=
      IU4103.unique atId.1 nz (atId.2 n (IU4103.typed atId.1 nz).1)
    rw [equivalent _ _ gx,equivalent _ _ gy]
    exact lt
  · exact incr _ _ _ _ gx gy lt

def Safe (a x : M.obj) : Prop :=
  a ≠ x ∧ ¬ IU4102.succ a x ∧ ¬ IU4102.succ x a

def deadline (P : RawPlan M) (L : M.obj) (r u : N M) :=
  if M.mem (rank P.I u) (rank P.I r) then S (S (firstRung P L u r)) else 0

theorem deadline_code (P : RawPlan M) (L : M.obj) {r u : Γ → N M} (dr : Num A r) (du : Num A u) :
    Num A (fun x => deadline P L (r x) (u x)) :=
  Num.cond ((rank_code (V.const P.I) du).mem (rank_code (V.const P.I) dr))
    (first_rung_code P L du dr).s.s (Num.const 0)

theorem one_rank_safe {P : RawPlan M} (ha : IU4102.ord P.a) {L : M.obj}
    (lad : IU4102.ladder M.omega P.a L) {C E Q W T A₀ G K M' B F' SS Y p : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    {r u j : N M} (ar : active P r) (au : active P u) (lr : IU4102.lim (rank P.I r))
    (late : deadline P L r u ≤ j) :
    Safe (rank P.I u) (rank P.I (rungIndex P L r j)) := by
  let a := rank P.I u
  let l := rank P.I r
  let x := rung L l j
  have rj := rung_actual ha lad diagram ar lr j
  rw [rj.2.2]
  change Safe a x
  have al : a ∈ P.a := active_mem au
  have ll' : l ∈ P.a := active_mem ar
  have xl : x ∈ l := rj.1
  have xp : x ∈ P.a := ha.1 _ ll' _ xl
  have lt : IU4102.tr l := ha.2 _ ll'
  have xt : IU4102.tr x := ha.2 _ xp
  by_cases h : a ∈ l
  · let k := firstRung P L u r
    let v := rung L l (S k)
    have late' : S (S k) ≤ j := by
      have hmem : M.mem (rank P.I u) (rank P.I r) := h
      unfold deadline at late
      rw [ite_eq_left hmem] at late
      exact late
    have kj : S k < j := by
      rcases late' with e|le
      · exact e ▸ next (S k)
      · exact IU823FO.trans (next (S k)) le
    have hv : v ∈ x := rung_increasing lad diagram ar lr kj
    have h₀ : IU4102.le a (rung L l k) := (first_rung_exact lad diagram ar lr h).1
    have hv' : v ∈ l := (rung_actual ha lad diagram ar lr (S k)).1
    have hvp : v ∈ P.a := ha.1 _ ll' _ hv'
    have vt : IU4102.tr v := ha.2 _ hvp
    have z : rung L l k ∈ v := rung_increasing lad diagram ar lr (next k)
    have av : a ∈ v := by
      rcases h₀ with m|e
      · exact vt _ z _ m
      · exact e.symm ▸ z
    have ax : a ∈ x := xt _ hv _ av
    refine ⟨fun e => IU4101.irref P.H x (e ▸ ax),fun hh => ?_,fun hh => ?_⟩
    · rcases (hh v).mp hv with va|e
      · exact IU4101.irref P.H v (vt _ av _ va)
      · exact IU4101.irref P.H v (e.symm ▸ av)
    · exact IU4101.irref P.H x (xt _ ax _ (IU4103.succMem hh))
  · have hla : l = a ∨ l ∈ a := by
      rcases IU4103.comparable P.H ha al ll' with (v|v)|v
      · exact (h v).elim
      · exact .inl v.symm
      · exact .inr v
    refine ⟨fun e => h (e.symm ▸ xl),fun hh => h (lt _ xl _ (IU4103.succMem hh)),fun hh => ?_⟩
    rcases hla with e|la
    · refine lr.2 ⟨x,?_⟩
      change IU4102.succ x l
      rw [e]
      exact hh
    · rcases (hh l).mp la with lx|e
      · exact IU4101.irref P.H l (lt _ xl _ lx)
      · exact IU4101.irref P.H l (e.symm ▸ xl)

def safeCutoff (P : RawPlan M) (L : M.obj) (r roster old : N M) :=
  plus old (stack (fun i => deadline P L r (look roster i)) (lo roster))

theorem safe_cutoff_exists {P : RawPlan M} (ha : IU4102.ord P.a) {L : M.obj}
    (lad : IU4102.ladder M.omega P.a L) {C E Q W T A₀ G K M' B F' SS Y p : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    {r : N M} (ar : active P r) (lr : IU4102.lim (rank P.I r)) (roster old : N M)
    (act : ∀ i : N M, i < lo roster → active P (look roster i)) :
    old ≤ safeCutoff P L r roster old ∧
      ∀ i j : N M, i < lo roster → safeCutoff P L r roster old ≤ j →
        Safe (rank P.I (look roster i)) (rank P.I (rungIndex P L r j)) := by
  let f := fun i : N M => deadline P L r (look roster i)
  have code : Inside f := graph_exists
    (deadline_code P L (Num.const r) ((Num.const roster).look (Num.norm (V.root M))))
  refine ⟨leP _ _,fun i j hi late => one_rank_safe ha lad diagram ar (act i hi) lr ?_⟩
  exact ll (ll (stack_traces_bound code hi) (leQ old _)) late

end IU4101SafeRungCutoff
