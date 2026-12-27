import LN8111Coverage

/-! Retain the least slot for each *point* of a section.
Distinct points remain eligible at every stage of the enumeration. -/
open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8111DC.LN
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}
variable {r : Real M} {q w n : N M} {p : Plays M} {f : Fn M}

open IU823FO.Machine (Smallest least)
def firstRaw (r : Real M) (i : N M) (z : M.obj) :=
  Smallest (fun j => graphRaw r j z) i

theorem first_family (r : Real M) : FamilyD (firstRaw r) := by
  intro Γ A i a n v
  apply D.and (graph_family r n v)
  apply D.allN
  let j := Num.norm (V.last A)
  exact (j.lt n.up).imp (graph_family r j v.up).neg

theorem first_iff (r : Real M) (z : M.obj) :
    (∃ i, graphRaw r i z) ↔ ∃ i, firstRaw r i z := by
  constructor
  · exact least (P:=fun i => graphRaw r i z)
      (graph_family r (Num.norm (V.root M)) (V.const z))
  rintro ⟨i,h⟩
  exact ⟨i,h.1⟩

theorem previous_coded (dc : DC M) (h : Thin r) (i : N M) :
    Coded (tripleBasis M) (fun t => ∃ j, j < i ∧ graphRaw r j ((triple M).addr t)) := by
  apply coded_union _ dc (P:=fun j z => j < i ∧ graphRaw r j z)
  · exact fun j v => (j.lt (Num.const i)).and (graph_family r j v)
  intro j
  have b := graph_coded dc h j
  by_cases l : j < i
  · exact coded_congr _ b (fun _ => and_iff_right l)
  exact coded_congr _ (coded_and _ b (coded_neg _ b))
    fun _ => iff_of_false (fun v => l v.1) (fun v => v.2 v.1)

theorem first_coded (dc : DC M) (h : Thin r) (i : N M) :
    Coded (tripleBasis M) (fun t => firstRaw r i ((triple M).addr t)) := by
  apply coded_congr _ (coded_and _ (graph_coded dc h i) (coded_neg _ (previous_coded dc h i)))
  intro t
  constructor
  · exact fun a => ⟨a.1,fun ⟨j,l,e⟩ => a.2 j l e⟩
  exact fun a => ⟨a.1,fun j l e => a.2 ⟨j,l,e⟩⟩

theorem first_value {y : Real M} {i : N M}
    (a : firstRaw r i ((triple M).addr (p,y))) :
    y = output r (addr p) (lo i) (hi i) :=
  ((graph_test r i (p,y)).mp a.1).2

def definedRaw (r : Real M) (i : N M) (z : M.obj) :=
  ∃ y : Real M, firstRaw r i (M.ordered z y.v)

theorem defined_family (r : Real M) : FamilyD (definedRaw r) := by
  intro Γ A i a n v
  apply D.exR
  exact first_family r n.up (v.up.ord (RV.view (V.last A)).v)

theorem first_read (r : Real M) (i : N M) (p : Plays M) (y : Real M) :
    firstRaw r i ((triple M).addr (p,y)) ↔
      definedRaw r i (addr p) ∧ y = output r (addr p) (lo i) (hi i) := by
  constructor
  · exact fun a => ⟨⟨y,a⟩,first_value a⟩
  rintro ⟨⟨s,b⟩,g⟩
  have eq : y = s := g.trans (first_value (p:=p) (y:=s) b).symm
  rw [eq]
  exact b

theorem defined_coded (dc : DC M) (h : Thin r) (i : N M) :
    Coded (playBasis M) (fun p => definedRaw r i (addr p)) := by
  apply extract _ dc
  apply countable_projection (P:=fun t => firstRaw r i ((triple M).addr t))
    dc (to_borel _ (first_coded dc h i))
  intro p
  exact ⟨M.empty,fun x y a b _ =>
    (first_value (p:=p) (y:=x) a).trans (first_value (p:=p) (y:=y) b).symm⟩

theorem first_series (dc : DC M) (h : Thin r) :
    ∃ G D : M.obj, BorelSeries (tripleBasis M) G ∧ BorelSeries (playBasis M) D ∧
      (∀ (i : N M) t, (triple M).test (read M G i.v) t ↔ firstRaw r i ((triple M).addr t)) ∧
      (∀ (i : N M) p, (plays M).test (read M D i.v) p ↔ definedRaw r i (addr p)) := by
  obtain ⟨G,g,a⟩ := collect_borel (tripleBasis M) dc (first_family r) (first_coded dc h)
  obtain ⟨D,d,b⟩ := collect_borel (playBasis M) dc (defined_family r) (defined_coded dc h)
  exact ⟨G,D,g,d,a,b⟩

end IU8111DC.LN
