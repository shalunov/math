import IU4101RecordKeyFilter
import IU4101FiniteRenderBorel
import IU4101FirstAlphabetBorel

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101OrdinalAlphabet
open IU4101TwoSortStage IU4101ActualRankQueries IU4101SuccessorRecords IU4101RawPayload IU4101NumericBorel
open IU4101FirstAlphabetBorel IU4101FiniteRenderBorel IU4101RecordKeyFilter IU4101CircuitExtension
open IU4102.Native Classical
noncomputable section
namespace IU4101PhysicalKeyBorel
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {R : M.obj}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 65000000
set_option maxRecDepth 16000

/- Key packet: original lower rank, whole test word, old name of a key. -/
def eqKey (P : RawPlan M) (B C E D : M.obj) (q i : N M) :=
  active P (lo q) ∧ symbolAt P B C E D (lo q) (hi (hi q)) =
    symbolAt P B C E D (lo q) (look (lo (hi q)) i)

theorem eq_key_code (P : RawPlan M) (B C E : M.obj)
    {D : Γ → M.obj} {q i : Γ → N M} (dD : V A D) (dq : Num A q) (di : Num A i) :
    IU823FO.D A (fun x => eqKey P B C E (D x) (q x) (i x)) :=
  (active_code P dq.lo).and ((symbol_at_code P B C E dD dq.lo dq.hi.hi).eq
    (symbol_at_code P B C E dD dq.lo (dq.hi.lo.look di)))

theorem eq_key_borel {P : RawPlan M} {C L C₀ E Q W T A₀ G K M' B F' SS Y p : M.obj}
    (basis : Refined P C R)
    (diagram : FixedDiagram M.omega P.a L C₀ E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (tw : IU4102.tower M.omega P.a L C₀ E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) :
    Presented R P.X (fun D q => eqKey P B C₀ E D (lo q) (hi q)) := by
  let r (z : N M) := cp (lo (lo z)) (cp (hi (hi (lo z))) (look (lo (hi (lo z))) (hi z)))
  have rc : MapCode r := fun d => d.lo.lo.cp (d.lo.hi.hi.cp (d.lo.hi.lo.look d.hi))
  exact ((alphabet_eq_borel basis diagram tw lad ha).pull rc).congr (fun x _ i => by simp only [r,AlphabetEq,lo_cp,hi_cp,eqKey])

def insertIf {p : M.obj → N M → N M → Prop} (D : M.obj) (t : N M) :=
  if p D (lo t) (lo (hi t)) then snoc (hi (hi t)) (lo (hi t)) else hi (hi t)

theorem insert_if_graph (P : RawPlan M) {C : M.obj} (basis : Refined P C R)
    {p : M.obj → N M → N M → Prop}
    (b : Presented R P.X (fun D q => p D (lo q) (hi q))) :
    Graph R P.X (insertIf (p:=p)) := by
  let e (z : N M) := cp (lo z) (lo (hi z))
  have ec : MapCode e := fun d => d.lo.cp d.hi.lo
  have hit : Presented R P.X (fun D q => p D (lo q) (lo (hi q))) :=
    (b.pull ec).congr (fun _ _ _ => by simp only [e,lo_cp,hi_cp])
  exact Graph.ite P hit
    (static P basis (f:=fun t => snoc (hi (hi t)) (lo (hi t))) (fun d => snoc_code d.hi.hi d.hi.lo))
    (static P basis (f:=fun t => hi (hi t)) (fun d => d.hi.hi))

theorem insert_if_internal {p : M.obj → N M → N M → Prop}
    (dP : ∀ {Γ : Type u} {A : Ctx M Γ} {D : Γ → M.obj} {q i : Γ → N M},
      V A D → Num A q → Num A i → IU823FO.D A (fun x => p (D x) (q x) (i x))) :
    Internal (insertIf (p:=p)) :=
  fun d t => Num.cond (dP d t.lo t.hi.lo) (snoc_code t.hi.hi t.hi.lo) t.hi.hi

def key_positions (P : RawPlan M) (B C E D : M.obj) (q : N M) :=
  positions (eqKey P B C E D q) (lo (lo (hi q)))

theorem key_positions_code (P : RawPlan M) (B C E : M.obj) : Internal (key_positions P B C E) :=
  fun d q => pos_code q.hi.lo.lo (eq_key_code P B C E d.up q.up (Num.norm (V.last _)))

theorem key_positions_graph {P : RawPlan M} {C L C₀ E Q W T A₀ G K M' B F' SS Y p : M.obj}
    (basis : Refined P C R)
    (diagram : FixedDiagram M.omega P.a L C₀ E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (tw : IU4102.tower M.omega P.a L C₀ E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) : Graph R P.X (key_positions P B C₀ E) := by
  have z := graph_iter P basis
    (b:=fun _ => emptyNum M) (n:=fun q => lo (lo (hi q))) (fun _ => Num.const (emptyNum M))
    (fun d => d.hi.lo.lo) (insert_if_internal (eq_key_code P B C₀ E))
    (insert_if_graph P basis (eq_key_borel basis diagram tw lad ha))
  exact z.congr (fun D _ q => by
    unfold run key_positions positions traceStep insertIf
    simp only [lo_cp,hi_cp])

theorem key_positions_exact (P : RawPlan M) (B C E D : M.obj) (q x : N M) :
    (∃ j : N M, j < lo (key_positions P B C E D q) ∧ look (key_positions P B C E D q) j = x) ↔
      x < lo (lo (hi q)) ∧ eqKey P B C E D q x :=
  member_positions (eq_key_code P B C E (V.const D) (Num.const q)) _ _

/- Triple packet: original lower rank, whole test word, full old triple word. -/
def keptHit (P : RawPlan M) (B C E D : M.obj) (q i : N M) :=
  active P (lo q) ∧ Seen P B C E D (lo q) (lo (hi q)) (hi (hi q)) i

theorem kept_hit_code (P : RawPlan M) (B C E : M.obj)
    {D : Γ → M.obj} {q i : Γ → N M} (dD : V A D) (dq : Num A q) (di : Num A i) :
    IU823FO.D A (fun x => keptHit P B C E (D x) (q x) (i x)) :=
  (active_code P dq.lo).and (seen_code P B C E dD dq.lo dq.hi.lo dq.hi.hi di)

theorem kept_hit_borel {P : RawPlan M} {C L C₀ E Q W T A₀ G K M' B F' SS Y p : M.obj}
    (basis : Refined P C R)
    (diagram : FixedDiagram M.omega P.a L C₀ E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (tw : IU4102.tower M.omega P.a L C₀ E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) :
    Presented R P.X (fun D q => keptHit P B C₀ E D (lo q) (hi q)) := by
  let r (z : N M) :=
    cp (cp (lo (lo (lo z))) (cp (lo (hi (lo (lo z))))
      (lo (look (hi (hi (lo (lo z)))) (hi (lo z)))))) (hi z)
  have rc : MapCode r := fun d =>
    (d.lo.lo.lo.cp (d.lo.lo.hi.lo.cp (d.lo.lo.hi.hi.look d.lo.hi).lo)).cp d.hi
  let seen := (eq_key_borel basis diagram tw lad ha).pull rc
  have hc : NumRel (fun q j : N M => lo j = q ∧ hi j < lo (lo (hi (lo q)))) :=
    fun q j => (j.lo.eq q).and (j.hi.lt q.lo.hi.lo.lo)
  let ex := seen.exists_where (Rel:=fun q j : N M => lo j = q ∧ hi j < lo (lo (hi (lo q)))) hc
  refine ex.congr (fun D _ q => ?_)
  constructor
  · rintro ⟨j,⟨e,lt⟩,h⟩
    simp only [r,eqKey,lo_cp,hi_cp,e] at h
    exact ⟨h.1,hi j,lt,h.2⟩
  · rintro ⟨h,j,lt,e⟩
    refine ⟨cp q j,⟨lo_cp _ _,by simpa only [lo_cp,hi_cp] using lt⟩,?_⟩
    simp only [r,eqKey,lo_cp,hi_cp]
    exact ⟨h,e⟩

def retained (P : RawPlan M) (B C E D : M.obj) (q : N M) :=
  positions (keptHit P B C E D q) (lo (hi (hi q)))

theorem retained_code (P : RawPlan M) (B C E : M.obj) : Internal (retained P B C E) :=
  fun d q => pos_code q.hi.hi.lo (kept_hit_code P B C E d.up q.up (Num.norm (V.last _)))

theorem retained_graph {P : RawPlan M} {C L C₀ E Q W T A₀ G K M' B F' SS Y p : M.obj}
    (basis : Refined P C R)
    (diagram : FixedDiagram M.omega P.a L C₀ E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (tw : IU4102.tower M.omega P.a L C₀ E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) : Graph R P.X (retained P B C₀ E) := by
  have z := graph_iter P basis
    (b:=fun _ => emptyNum M) (n:=fun q => lo (hi (hi q))) (fun _ => Num.const (emptyNum M))
    (fun d => d.hi.hi.lo) (insert_if_internal (kept_hit_code P B C₀ E))
    (insert_if_graph P basis (kept_hit_borel basis diagram tw lad ha))
  exact z.congr (fun D _ q => by
    unfold run retained positions traceStep insertIf
    simp only [lo_cp,hi_cp])

theorem retained_exact {P : RawPlan M} {B C E D : M.obj} {q : N M} (h : active P (lo q)) :
    retained P B C E D q = filterIndex P B C E D (lo q) (lo (hi q)) (hi (hi q)) := by
  unfold retained filterIndex keptHit
  simp only [h,true_and]

end IU4101PhysicalKeyBorel
