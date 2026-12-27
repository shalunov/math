import LN8111First

/-! Internal partial Borel functions and disjoint enumeration of
the original predicate. The domain of a restriction is Borel for
every Borel test on the actual play/real pair. -/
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

theorem restricted_borel (dc : DC M) (g : (triple M).Borel P)
    (s : ∀ p x y, P (p,x) → P (p,y) → x = y)
    (Q : Triple M → Prop) (b : (triple M).Borel Q) :
    (plays M).Borel (fun p => ∃ y, P (p,y) ∧ Q (p,y)) := by
  have a := coded_and (tripleBasis M) (extract _ dc g) (extract _ dc b)
  apply countable_projection (P:=fun z => P z ∧ Q z) dc (to_borel _ a)
  exact fun p => ⟨M.empty,fun x y h k _ => s p x y h.1 k.1⟩

/-- BorelSeries supplies the exact internal sequence, code book,
unique evaluations, on-chart support and Borel tests. -/
structure Enumeration (P : Triple M → Prop) (G D : M.obj) : Prop where
  graphs : BorelSeries (tripleBasis M) G
  domains : BorelSeries (playBasis M) D
  slots : ∃ r : Real M, Well r ∧ Thin r ∧
    (∀ t, P t ↔ eval (tripleBasis M) r ((triple M).addr t)) ∧
    (∀ (i : N M) p y, (triple M).test (read M G i.v) (p,y) ↔
      firstRaw r i ((triple M).addr (p,y))) ∧
    ∀ (i : N M) p y, (triple M).test (read M G i.v) (p,y) ↔
      (plays M).test (read M D i.v) p ∧ y = output r (addr p) (lo i) (hi i)
  single : ∀ (i : N M) p x y, (triple M).test (read M G i.v) (p,x) →
    (triple M).test (read M G i.v) (p,y) → x = y
  disjoint : ∀ (i j : N M) t, (triple M).test (read M G i.v) t →
    (triple M).test (read M G j.v) t → i = j
  covers : ∀ p y, P (p,y) ↔ ∃ i : N M, (triple M).test (read M G i.v) (p,y)
  sound : ∀ (i : N M) t, (triple M).test (read M G i.v) t → P t
  defined : ∀ (i : N M) p, (plays M).test (read M D i.v) p ↔
    ∃ y, (triple M).test (read M G i.v) (p,y)
  empty : ∀ p, (¬∃ y, P (p,y)) ↔ ∀ (i : N M) y, ¬ (triple M).test (read M G i.v) (p,y)
  readback : ∀ (i : N M) (Q : Triple M → Prop), (triple M).Borel Q →
    (plays M).Borel (fun p => ∃ y, (triple M).test (read M G i.v) (p,y) ∧ Q (p,y))

theorem lusin_novikov (M : Model.{u}) (dc : DC M) (P : Triple M → Prop)
    (b : (triple M).Borel P)
    (t : ∀ p : Plays M, AtMostCountable M (fun y => P (p,y))) :
    ∃ G D, Enumeration P G D := by
  obtain ⟨r,d,h,e,c⟩ := slots_for (P:=P) dc b t
  obtain ⟨G,D,g,k,a,u⟩ := first_series dc h
  have coord (i : N M) (p : Plays M) (y : Real M) :
      (triple M).test (read M G i.v) (p,y) ↔
      (plays M).test (read M D i.v) p ∧ y = output r (addr p) (lo i) (hi i) := by
    exact (a i (p,y)).trans ((first_read r i p y).trans (and_congr (u i p).symm Iff.rfl))
  have single (i : N M) (p : Plays M) (x y : Real M)
      (l : (triple M).test (read M G i.v) (p,x))
      (m : (triple M).test (read M G i.v) (p,y)) : x = y :=
    ((coord i p x).mp l).2.trans ((coord i p y).mp m).2.symm
  have covers (p : Plays M) (y : Real M) :
      P (p,y) ↔ ∃ i : N M, (triple M).test (read M G i.v) (p,y) :=
    (c p y).trans ((first_iff r _).trans (exists_congr fun i => (a i (p,y)).symm))
  refine ⟨G,D,g,k,⟨r,d,h,e,fun i p y => a i (p,y),coord⟩,single,?_,covers,?_,?_,?_,?_⟩
  · intro i j z l m
    exact Machine.Smallest.eq ((a i z).mp l) ((a j z).mp m)
  · rintro i ⟨p,y⟩ l
    exact (covers p y).mpr ⟨i,l⟩
  · intro i p
    exact ⟨fun l => ⟨_,(coord i p _).mpr ⟨l,rfl⟩⟩,
      fun ⟨y,l⟩ => ((coord i p y).mp l).1⟩
  · intro p
    constructor
    · exact fun l i y m => l ⟨y,(covers p y).mpr ⟨i,m⟩⟩
    rintro l ⟨y,m⟩
    obtain ⟨i,o⟩ := (covers p y).mp m
    exact l i y o
  exact fun i => restricted_borel dc (g.2.2 i).2 (single i)

end IU8111DC.LN
