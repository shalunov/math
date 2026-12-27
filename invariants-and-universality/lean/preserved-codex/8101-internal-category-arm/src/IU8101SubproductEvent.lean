import IU8101Relative

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace Category
variable {X Dm C R E W O U L x y z t : M.obj} {h n m : N M}
open ProductSpace

variable {D Y I J : M.obj} {P : M.obj → Prop}

variable {G : M.obj}

/-- The chosen ball is imposed at every selected index. -/
def Regions (M : Model.{u}) (X Dm C E G U : M.obj) :=
  ∀ i : N M, ∀ z, M.mem z (Part M X (one i)) →
    (M.mem (read M z i.v) (read M U i.v) ↔
      (Selected M X Dm C E G i → (unitSpace X Dm C i).Ball (side X Dm C G i) z))

theorem Restriction.comeager (r : Restriction M X Dm C R U Y D)
    (ad : AD M) (k : Regions M X Dm C E G U) :
    RelativeSmall M U Dm D M.omega
      (fun z => ¬ AllSides M X Dm C E G (q M X E M.omega z)) := by
  let T := full M Y Dm D
  let w : M.sub M.omega M.omega := fun _ h => h
  let F := fun (i : N M) z => Selected M X Dm C E G i ∧
    M.mem (read M z i.v) (read M U i.v) ∧ ¬ M.mem (rest M (one i) z) (read M G i.v)
  have d : IU8111DC.FamilyD F := fun j v => (selectedD _ _ _ _ _ j).and
    (((v.rd j.v).mem ((V.const U).rd j.v)).and
      ((restV (oneV j) v).mem ((V.const G).rd j.v)).neg)
  have t (i : N M) : T.Small (F i) := by
    by_cases e : Selected M X Dm C E G i
    · have c := (e.sides ad r.original).1
      apply (r.small_cylinder ad (one_sub i) c).mono
      intro z hz v
      have a := k i _ (rest_mem (one_omega i) (r.larger w _ hz))
      rw [(rest_spec _ _ _).2 i.v ((one_iff i _).mpr rfl)] at a
      exact ⟨a.mp v.2.1 e,v.2.2⟩
    exact small_empty T (fun _ _ v => e v.1)
  apply (r.relative ad w).mpr
  apply ((r.dense_subproduct ad w).union (small_countable ad d t)).mono
  intro z hz a
  by_cases l : Within M M.omega U z
  · apply Or.inr
    apply byContradiction
    intro v
    apply a
    exact (allSides_iff Dm C E G (r.larger w _ hz)).mpr fun i e =>
      byContradiction fun b => v ⟨i,e,l i i.ok,b⟩
  exact .inl l

theorem Restriction.covered (r : Restriction M X Dm C R U Y D) (ad : AD M)
    (e : Covered M X Dm C E P) :
    RelativeSmall M U Dm D M.omega (Lift M X E P) := by
  obtain ⟨f,G,⟨H,u⟩,_,k,w⟩ := e
  let F := fun i z => M.mem (rest M (initial M (val M H i).v) (q M X E M.omega z)) (read M G i.v)
  have d : IU8111DC.FamilyD F := fun j v =>
    (restV (prefixV (Num.val (V.const H) j).v)
      (qV (V.const _) (V.const _) (V.const _) v)).mem ((V.const G).rd j.v)
  have t (i) : (full M Y Dm D).Small (F i) := by
    unfold F
    rw [u.val_eq]
    apply (r.small_cylinder ad (n:=f i) (I:=initial M (f i).v) (fun _ h => h) (k i).2).mono
    intro z _ h
    rwa [q_rest (prefix_sub (f i))]
  let a : M.sub M.omega M.omega := fun _ h => h
  apply (r.relative ad a).mpr
  apply (small_countable ad d t).mono
  intro z hz v
  obtain ⟨i,b⟩ := w _ (q_mem (r.larger a _ hz)) v
  exact ⟨i,by unfold F; rwa [u.val_eq]⟩

theorem Restriction.obstruction (r : Restriction M X Dm C R U Y D)
    (ad : AD M) (k : Regions M X Dm C E G U) :
    ¬ Covered M X Dm C E (AllSides M X Dm C E G) := by
  intro c
  let a : M.sub M.omega M.omega := fun _ h => h
  have h := (r.relative ad a).mp (r.covered ad c)
  have l := (r.relative ad a).mp (r.comeager ad k)
  apply r.relative_baire ad a 0
  apply (r.relative ad a).mpr
  exact (h.union l).mono (fun _ _ _ => em _)

end Category
end IU8101.FO
