import IU882ActualBound
open IU823FO IU16410 IU882 Classical
noncomputable section
namespace IU882.Fair
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M}
variable {p q f : Fn M} {x y z : Real M} {r t : Γ → Real M}


def full (M : Model.{u}) (A : M.obj) := Conull M fun z => M.mem (cls z) A
def typical (M : Model.{u}) (p : M.obj → Prop) := Conull M fun z => p (cls z)
def rows (M : Model.{u}) (P : M.obj → M.obj → Prop) :=
  typical M fun x => typical M (P x)

theorem dSub {x y : Γ → M.obj} (a : V A x) (b : V A y) :
    D A (fun i => M.sub (x i) (y i)) := by unfold Sets.sub; fo

set_option maxHeartbeats 4200000 in
theorem dBudget (h : RV A r) (k : Num A a) :
    D A (fun i => Budget (r i) (a i)) := by
  unfold Budget
  repeat' first | with_reducible apply dSub | with_reducible apply dCylinder | fo882
  · exact h.up.up.up.up.up
  · exact h.up.up.up.up.up.up.up
  · exact h.up.up.up.up.up.up.up

theorem dFull (M : Model.{u}) : D (base M) (full M) := by
  unfold full Conull
  repeat' first | with_reducible apply D.allR | with_reducible apply dBudget | with_reducible apply dCylinder | fo882

theorem trivial_full (M : Model.{u}) : full M (Q M) := by
  intro n
  refine ⟨blank M,fun k => ⟨M.empty,?_,?_⟩,fun x h =>
    (h ((q_spec _).mpr ⟨_,rfl⟩)).elim⟩
  · rintro _ _ _ _ ⟨_,a,_⟩
    exact (M.empty_spec _ a).elim
  · rintro _ _ _ _ _ _ _ _ ⟨_,a,_⟩
    exact (M.empty_spec _ a).elim

theorem mono {P R : M.obj → Prop} (h : typical M P)
    (e : ∀ x, M.mem x (Q M) → P x → R x) : typical M R := by
  intro n
  obtain ⟨O,a,b⟩ := h n
  exact ⟨O,a,fun x l => b x (fun k => l (e _ ((q_spec _).mpr ⟨_,rfl⟩) k))⟩

def Undecided (M : Model.{u}) :=
  ∃ A, M.sub A (Q M) ∧ ¬ full M A ∧ ¬ full M (diff M (Q M) A)
def Conflict (M : Model.{u}) :=
  ∃ H, rows M (M.atPair H) ∧ rows M (fun y x => ¬ M.atPair H x y)

theorem conflict {P : M.obj → M.obj → Prop}
    (d : D (base M) (fun z => P (First M z) (Second M z)))
    (a : rows M P) (b : rows M fun y x => ¬ P x y) : Conflict M := by
  obtain ⟨H,k⟩ := realize_relation (Q M) P d
  exact ⟨H,mono a (fun x e l => mono l fun y h => (k x y e h).mpr),
    mono b (fun y e l => mono l fun x h v t => v ((k x y h e).mp t))⟩

/-- Empty triple intersection of conull events gives a single relation
whose opposite iterated conull tests both succeed. -/
theorem triple_conflict {A B C : M.obj} (a : full M A) (b : full M B) (c : full M C)
    (e : ∀ x, M.mem x (Q M) → M.mem x A → M.mem x B → ¬ M.mem x C) : Conflict M := by
  let P := fun x y => M.mem x A ∧
    ((M.mem x B ∧ M.mem y C) ∨ (¬ M.mem x B ∧ M.mem y B))
  apply conflict (P:=P)
  · unfold P
    repeat' first | with_reducible apply vFirst | with_reducible apply vSecond | fo882
  · apply mono (P:=fun x => M.mem x A) a
    intro x _ u
    by_cases l : M.mem x B
    · exact mono (P:=fun y => M.mem y C) c fun _ _ t => ⟨u,.inl ⟨l,t⟩⟩
    · exact mono (P:=fun y => M.mem y B) b fun _ _ t => ⟨u,.inr ⟨l,t⟩⟩
  · apply mono (P:=fun y => M.mem y A) a
    intro y v u
    by_cases l : M.mem y B
    · apply mono (P:=fun x => M.mem x B) b
      rintro x _ i ⟨_,⟨_,w⟩|⟨j,_⟩⟩
      · exact e y v u l w
      · exact j i
    · apply mono (P:=fun x => M.mem x C) c
      rintro x k i ⟨h,⟨j,_⟩|⟨_,w⟩⟩
      · exact e x k h j i
      · exact l w
end IU882.Fair
