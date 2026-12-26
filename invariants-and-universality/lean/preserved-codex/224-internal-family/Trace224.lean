import Queries224
open IU16410 IU823FO
noncomputable section
namespace IU224
universe u
open Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 2500
variable {M : Model.{u}}


structure UF (M : Model.{u}) (T U : M.obj) : Prop where
  sub : ∀ B, M.mem B U → M.sub B T
  top : M.mem T U
  proper : ¬ M.mem M.empty U
  up : ∀ B C, M.mem B U → M.sub B C → M.sub C T → M.mem C U
  meet : ∀ B C, M.mem B U → M.mem C U → M.mem (onSet M B fun t => M.mem t C) U
  dec : ∀ B, M.sub B T → (M.mem (onSet M T fun t => ¬ M.mem t B) U ↔ ¬ M.mem B U)

def col (M : Model.{u}) (T B n : M.obj) := onSet M T fun t => M.mem n (read M B t)

def errors (M : Model.{u}) (T U B t : M.obj) :=
  onSet M M.omega fun n => ¬ (M.mem n (read M B t) ↔ M.mem (col M T B n) U)

def first (M : Model.{u}) (Z : M.obj) :=
  pick M.empty fun n => M.mem n Z ∧ ∀ j, M.mem j n → ¬ M.mem j Z

def indices (M : Model.{u}) (T U B : M.obj) := graph M T fun t => first M (errors M T U B t)

def inverse (M : Model.{u}) (T k X : M.obj) := onSet M T fun t => M.mem (read M k t) X

def traceSet (M : Model.{u}) (T U k : M.obj) :=
  onSet M (M.power M.omega) fun X => M.mem (inverse M T k X) U

variable [Logic M] {Γ : Type u} {A : Ctx M Γ} {T U B : M.obj}

theorem first_min {Z : M.obj} (h : M.sub Z M.omega) (ne : Z ≠ M.empty) :
    M.mem (first M Z) Z ∧ ∀ j, M.mem j (first M Z) → ¬ M.mem j Z := by
  apply unique (M.foundation Z ne)
  intro a b ha hb
  rcases Logic.split ⟨a,h _ ha.1⟩ ⟨b,h _ hb.1⟩ with (e|k)|k
  · exact congrArg N.v e
  · exact (hb.2 a k ha.1).elim
  · exact (ha.2 b k hb.1).elim

theorem colV (T B : M.obj) {n : Γ → M.obj} (hn : V A n) :
    V A (fun x => col M T B (n x)) := by unfold col; apply setV; code224

theorem errorsD (T U B : M.obj) {t n : Γ → M.obj} (ht : V A t) (hn : V A n) :
    D A (fun x => ¬ (M.mem (n x) (read M B (t x)) ↔ M.mem (col M T B (n x)) U)) :=
  Logic.neg (Logic.iff (Logic.mem hn (Logic.get (Logic.fixed B) ht))
    (Logic.mem (colV _ _ hn) (Logic.fixed U)))

theorem error_mem (T U B t n : M.obj) : M.mem n (errors M T U B t) ↔
    M.mem n M.omega ∧ ¬ (M.mem n (read M B t) ↔ M.mem (col M T B n) U) :=
  on_iff _ (errorsD _ _ _ (Logic.fixed t) Logic.root) n

theorem indexV (T U B : M.obj) : V (base M) (fun t => first M (errors M T U B t)) := by
  have h : V (base M) (errors M T U B) := by
    unfold errors; apply setV; apply errorsD <;> code224
  unfold first; apply Logic.sel; exact Logic.fixed _
  cell224 <;> exact Logic.lift (Logic.lift h)

theorem index_maps (T U B : M.obj) : Maps M T M.omega (indices M T U B) := by
  have v := indexV T U B
  unfold indices
  constructor
  · intro t ht
    rw [lookup v ht]
    have sub : M.sub (errors M T U B t) M.omega := fun _ h => ((error_mem _ _ _ _ _).mp h).1
    by_cases h : errors M T U B t = M.empty
    · rw [h]; unfold first pick; split
      · rename_i ex; obtain ⟨n,⟨hn,_⟩,_⟩ := ex; exact (M.empty_spec _ hn).elim
      exact M.infinity.1.1
    exact sub _ (first_min sub h).1
  intro z
  rw [graph_iff _ v]
  exact ⟨fun ⟨i,h,e⟩ => ⟨i,h,by rw [lookup v h,e]⟩,
    fun ⟨i,h,e⟩ => ⟨i,h,by rwa [lookup v h] at e⟩⟩

theorem trace_read (T U B : M.obj) (r : Real M) :
    M.mem r.v (traceSet M T U (indices M T U B)) ↔
      ∃ C, M.mem C U ∧ ∀ t, M.mem t C ↔ M.mem t T ∧ M.mem (first M (errors M T U B t)) r.v := by
  have d (k : M.obj) : D (base M) fun x => M.mem (inverse M T k x) U := by
    apply Logic.mem; unfold inverse; apply setV; code224
    exact Logic.fixed _
  rw [traceSet,on_iff _ (d _),and_iff_right ((M.power_spec _ _).mpr r.sub)]
  have a (t) : M.mem t (inverse M T (indices M T U B) r.v) ↔
      M.mem t T ∧ M.mem (first M (errors M T U B t)) r.v := by
    rw [inverse,on_iff _ (p:=fun x => M.mem (read M (indices M T U B) x) r.v) (by code224)]
    exact and_congr_right fun ht => by rw [indices,lookup (indexV T U B) ht]
  exact ⟨fun h => ⟨_,h,a⟩,fun ⟨C,h,e⟩ => (M.ext C _ fun t => (e t).trans (a t).symm) ▸ h⟩

end IU224
