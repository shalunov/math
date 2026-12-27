import IU8101SplitFactor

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

variable {G : M.obj}
def Selected (M : Model.{u}) (X Dm C E G : M.obj) (i : N M) :=
  Divided M X Dm C E i (read M G i.v)

theorem selectedD (X Dm C E G : M.obj) {i : Γ → N M} (n : Num A i) :
    D A (fun z => Selected M X Dm C E G (i z)) :=
  dividedD _ _ _ _ n ((V.const G).rd n.v)

theorem unbounded (ad : AD M) (p : CBER M X Dm C R E)
    (t : ¬ ∃ h, TailErgodic M X Dm E h) :
    ∃ G, On M M.omega G ∧ ∀ h : N M, ∃ i, h ≤ i ∧ Selected M X Dm C E G i := by
  let P := fun (i : N M) r => ∀ U, Divided M X Dm C E i U →
    Divided M X Dm C E i (dec X Dm C i r)
  have d : IU821FO.ChoiceDef M P := by
    intro Δ B i r n u
    apply D.all
    exact (dividedD _ _ _ _ n.up (V.last _)).imp (dividedD _ _ _ _ n.up (decV _ _ _ n.up u.up))
  have e (i : N M) : ∃ r, P i r := by
    by_cases a : ∃ U, Divided M X Dm C E i U
    · obtain ⟨U,w⟩ := a
      obtain ⟨r,l⟩ := w.coded ad p.codes
      exact ⟨r,fun _ _ => l⟩
    exact ⟨⟨M.empty,fun _ v => (M.empty_spec _ v).elim⟩,fun U b => (a ⟨U,b⟩).elim⟩
  obtain ⟨K,w⟩ := IU821FO.real_choice ad d e
  let f := fun i : N M => dec X Dm C i (IU821FO.entry M K i)
  let j := Num.norm (V.root M)
  obtain ⟨G,u⟩ := IU641.FO.seq_exists (x:=f) (decV _ _ _ j (IU821FO.entryD (V.const K) j))
  refine ⟨G,(on_omega M G).mpr ?_,fun h => ?_⟩
  · rw [show (fun i : N M => read M G i.v) = f from funext (IU641.FO.seq_read u)]
    exact u
  apply byContradiction
  intro l
  apply t
  refine ⟨h,fun i hi => (only_at X Dm C i).to_factor (unit_valid p.codes i) p.family ?_⟩
  intro U b a
  apply byContradiction
  intro v
  apply l
  refine ⟨i,hi,?_⟩
  unfold Selected
  rw [IU641.FO.seq_read u]
  exact w i U ⟨b,a,not_or.mp v⟩

def Side (M : Model.{u}) (X Dm C G : M.obj) (i b : N M) :=
  (unitSpace X Dm C i).Local b (fun z => M.mem z (read M G i.v))
theorem sideD (X Dm C G : M.obj) {i b : Γ → N M} (n : Num A i) (v : Num A b) :
    D A (fun z => Side M X Dm C G (i z) (b z)) :=
  (full M X Dm C).smallBlockD (P:=fun z x => (unitSpace X Dm C (i z)).Ball (b z) x ∧
    ¬ M.mem x (read M G (i z).v)) (oneV n)
    (((full M X Dm C).ballBlockD (oneV n.up.up) v.up.up (V.last _)).and
      ((V.last _).mem ((V.const G).rd n.up.up.v)).neg)
def side (X Dm C G : M.obj) (i : N M) := pick 0 (Machine.Smallest (Side M X Dm C G i))

theorem sideN (X Dm C G : M.obj) {i : Γ → N M} (n : Num A i) :
    Num A (fun z => side X Dm C G (i z)) := by
  unfold side Machine.Smallest
  apply Num.pick
  repeat' first | with_reducible apply sideD | fo2

theorem Selected.sides (s : Selected M X Dm C E G n) (ad : AD M) (p : Codes M X Dm C R) :
    Side M X Dm C G n (side X Dm C G n) ∧
    ∃ b, (unitSpace X Dm C n).Local b (fun z => ¬ M.mem z (read M G n.v)) := by
  have a := unit_valid p n
  have b := borel_bp a ad (U:=read M G n.v) ((bounded_chart p (one_sub n) _).mp s.1)
  have d : Definable (M:=M) (fun z => M.mem z (read M G n.v)) := fun v => v.mem (V.const _)
  obtain ⟨j,v⟩ := Machine.least (P:=Side M X Dm C G n)
    (sideD _ _ _ _ (Num.const _) (Num.norm (V.root M))) ((b.positive a ad d).mp s.2.2.1)
  have l : side X Dm C G n = j := pick_spec (p:=Machine.Smallest (Side M X Dm C G n))
    v (fun _ t => Machine.Smallest.eq t v)
  rw [l]
  exact ⟨v.1,(b.neg.positive a ad d.neg).mp s.2.2.2⟩
end Category
end IU8101.FO
