import FirstJump.Internal.Shifted.Recurrence
import FirstJump.Internal.Shifted.Selection
import RR.ModelReadRecord
import RR.ModelFixedPrograms
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

open Consumer
variable {F : Real M → M.obj} {b r R s v : Real M}

/-- Positive information about R is enough. This description of the
upper cone of an output uses no uniform choice of its representatives. -/
def RecordAt (F : Real M → M.obj) (b R r : Real M) :=
  ∀ v, F (join b r) = degree v → ∀ O, TLe v O ↔ TLe r O ∧ Scans O R

theorem join_congr {x y : Real M} (b : Real M) (e : degree x = degree y) :
    degree (join b x) = degree (join b y) := by
  obtain ⟨l,t⟩ := (degree_eq _ _).mp e
  exact (degree_eq _ _).mpr ⟨join_le (join_l _ _) (l.trans (join_r _ _)),
    join_le (join_l _ _) (t.trans (join_r _ _))⟩

theorem RecordAt.transport (h : RecordAt F b R r) (f : DegreeMap F)
    (e : degree s = degree r) : RecordAt F b R s := by
  intro v a O
  rw [f.2.2 _ _ (join_congr b e)] at a
  obtain ⟨l,t⟩ := (degree_eq _ _).mp e
  exact (h v a O).trans ⟨fun w => ⟨l.trans w.1,w.2⟩, fun w => ⟨t.trans w.1,w.2⟩⟩

theorem record_at {g : Real M → Real M} (a : F (join b r) = degree (g r))
    (h : Recovers g R r) (u : Raises F (join b r)) : RecordAt F b R r := by
  obtain ⟨y,d,w,_⟩ := u
  have p := (join_r b r).trans (w.trans ((degree_eq _ _).mp (d.symm.trans a)).1)
  intro v e O
  obtain ⟨l,t⟩ := (degree_eq _ _).mp (e.symm.trans a)
  constructor
  · intro m
    have y := t.trans m
    have j := p.trans y
    exact ⟨j,(scans_of_le (graph_le (join_le j y))).through h.1⟩
  rintro ⟨i,q⟩
  have a := scans_graph.mp ((q.join_right (graph_le i)).through h.2)
  exact l.trans ((join_r _ _).trans a)

theorem record_saturate (ad : AD M) (f : DegreeMap F)
    (u : ∀ r, Raises F (join b r)) {g : Real M → Real M} {E : Real M}
    (w : Field (fun x => (g x).v)) (l : ∀ x, ¬AllOpen E x → F (join b x) = degree (g x))
    (p : Positive (fun x => ¬ AllOpen E x ∧ Recovers g R x)) :
    ∃ X, ∀ r, MartinLof X r → RecordAt F b R r := by
  obtain ⟨k,v⟩ := p
  obtain ⟨i,t⟩ := Representation.fixed_positive ad w v
  obtain ⟨X,h⟩ := saturate ad (P:=Representation.Fixed g R E i)
    (fun x => Representation.fixedD w R E (Num.const _) x) ⟨_,t⟩
  refine ⟨X,fun r y => ?_⟩
  obtain ⟨x,e,z⟩ := h r y
  obtain ⟨j,gx⟩ := (Representation.recover_iff _ _ _ _).mpr ⟨i,z⟩
  exact (record_at (l _ j) gx (u x)).transport f e

/-- The fixed record is used in both directions at both tapes. -/
theorem adjoining_record (f : DegreeMap F)
    (p : RecordAt F b R r) (q : RecordAt F b R (join r s))
    (d : F (join b r) = degree v) :
    F (join (join b r) s) = degree (join v s) := by
  obtain ⟨y,e⟩ := f.2.1 (join b (join r s))
  have a : degree (join (join b r) s) = degree (join b (join r s)) := by
    apply (degree_eq _ _).mpr
    exact ⟨join_le (join_le (join_l _ _) ((join_l _ _).trans (join_r _ _)))
      ((join_r _ _).trans (join_r _ _)),join_le ((join_l _ _).trans (join_l _ _))
      (join_le ((join_r _ _).trans (join_l _ _)) (join_r _ _))⟩
  rw [f.2.2 _ _ a,e]
  apply (degree_eq _ _).mpr
  have u := (q y e y).mp (TLe.refl _)
  have t := (p v d (join v s)).mp (join_l _ _)
  exact ⟨(q y e _).mpr ⟨join_le t.1 (join_r _ _),t.2⟩,
    join_le ((p v d _).mpr ⟨(join_l _ _).trans u.1,u.2⟩) ((join_r _ _).trans u.1)⟩

end FirstJump.Internal.Shifted
