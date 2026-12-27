import LN8111Codes

/-! The original point predicate, the closed certificate and coverage
of every point of the section by the actual isolated slots. -/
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

variable {P : Triple M → Prop}

theorem thin_code (d : Well r) (e : ∀ x, P x ↔ eval (tripleBasis M) r ((triple M).addr x))
    (t : ∀ p : Plays M, AtMostCountable M (fun y => P (p,y))) : Thin r := by
  intro p
  obtain ⟨J,m⟩ := t p
  refine ⟨J,fun f g u v a b z => ?_⟩
  have l := (branch_iff u).mp a
  have n := (branch_iff v).mp b
  exact closed_injective d u v l n (m (realOf f) (realOf g)
    ((e (p,_)).mpr (closed_sound d u l).1) ((e (p,_)).mpr (closed_sound d v n).1) z)

theorem slot_coverage (d : Well r) (e : ∀ x, P x ↔ eval (tripleBasis M) r ((triple M).addr x))
    (h : Thin r) (p : Plays M) (y : Real M) :
    P (p,y) ↔ ∃ i, graphRaw r i ((triple M).addr (p,y)) := by
  constructor
  · intro a
    have u := encode_in r p y
    obtain ⟨q,w,b,g⟩ := every_branch h u ((branch_iff u).mpr (closed_complete d ((e (p,y)).mp a)))
    refine ⟨cp q w,(graph_test r _ _).mpr ?_⟩
    rw [lo_cp,hi_cp]
    exact ⟨b,((congrArg realOf g).trans (encode_real r p y)).symm⟩
  rintro ⟨i,m⟩
  obtain ⟨a,g⟩ := (graph_test r i (p,y)).mp m
  obtain ⟨u,b⟩ := on_isolated (p:=p) a
  change y = output r (addr p) (lo i) (hi i) at g
  rw [g]
  exact (e (p,_)).mpr (closed_sound d u ((branch_iff u).mp b)).1

theorem slots_for (dc : DC M) (b : (triple M).Borel P)
    (t : ∀ p : Plays M, AtMostCountable M (fun y => P (p,y))) :
    ∃ r : Real M, Well r ∧ Thin r ∧
      (∀ x, P x ↔ eval (tripleBasis M) r ((triple M).addr x)) ∧
      ∀ p y, P (p,y) ↔ ∃ i, graphRaw r i ((triple M).addr (p,y)) := by
  obtain ⟨r,d,e⟩ := extract (tripleBasis M) dc b
  have h := thin_code (P:=P) d e t
  exact ⟨r,d,h,e,slot_coverage d e h⟩

end IU8111DC.LN
