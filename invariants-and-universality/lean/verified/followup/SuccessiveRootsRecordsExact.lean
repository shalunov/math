module
public import SuccessiveRootsStageRecurrenceExact

@[expose] public section
universe u v
namespace InvariantsUniversality.SuccessiveRoots
open scoped Classical BigOperators InvariantsUniversality.LevelDivision InvariantsUniversality.LevelDivision.Code
open InvariantsUniversality.LevelDivision InvariantsUniversality.LevelDivision.Code
open InvariantsUniversality.Coordinates
noncomputable section

abbrev Values (s : ℕ) := LevelForms CantorLex s
abbrev Arguments (s : ℕ) := Fin s → FactorialCompletion CantorLex

structure Recorded {P : Type u} [MeasurableSpace P] {s : ℕ} (f : P → Values s) where
  lev : P → ℕ
  lev_meas : Measurable lev
  pos : ∀ x, 0 < lev x
  bound : ∀ x, IsAtLevel (f x).val (pos x)
  eval : Measurable (fun q : P × Arguments s => (f q.1).val q.2)

namespace Recorded
variable {P : Type u} [MeasurableSpace P] {Q : Type v} [MeasurableSpace Q] {s : ℕ}

def zero : Recorded (fun _ : P => (0 : Values s)) :=
  ⟨fun _ => 1,measurable_const,fun _ => Nat.one_pos,
    fun _ => ⟨⟨0,rfl⟩,fun _ => nsmul_zero _⟩,measurable_const⟩

def pull {f : P → Values s} (a : Recorded f) (q : Q → P) (hq : Measurable q) : Recorded (f ∘ q) :=
  ⟨a.lev ∘ q,a.lev_meas.comp hq,fun x => a.pos (q x),fun x => a.bound (q x),
    a.eval.comp ((hq.comp measurable_fst).prodMk measurable_snd)⟩

theorem atLevel_add {d : ℕ} (h : 0 < d) {f g : CompletionForm CantorLex s}
    (hf : IsAtLevel f h) (hg : IsAtLevel g h) : IsAtLevel (f+g) h := by
  obtain ⟨⟨a,rfl⟩,ha⟩ := hf
  obtain ⟨⟨b,rfl⟩,hb⟩ := hg
  exact ⟨⟨a+b,rfl⟩,fun x => by rw [add_apply,nsmul_add,ha x,hb x,add_zero]⟩

theorem atLevel_zsmul {d : ℕ} (h : 0 < d) {f : CompletionForm CantorLex s}
    (hf : IsAtLevel f h) (z : ℤ) : IsAtLevel (z • f) h := by
  obtain ⟨⟨a,rfl⟩,ha⟩ := hf
  exact ⟨⟨z • a,rfl⟩,fun x => by rw [smul_apply,smul_comm,ha x,smul_zero]⟩

def add {f g : P → Values s} (a : Recorded f) (b : Recorded g) :
    Recorded (fun x => f x + g x) where
  lev x := a.lev x * b.lev x
  lev_meas := (measurable_of_countable (fun p : ℕ × ℕ => p.1*p.2)).comp (a.lev_meas.prodMk b.lev_meas)
  pos x := Nat.mul_pos (a.pos x) (b.pos x)
  bound x := atLevel_add _ (promote_level (a.pos x) _ (dvd_mul_right _ _) (a.bound x))
    (promote_level (b.pos x) _ (dvd_mul_left _ _) (b.bound x))
  eval := (codedFinsupp_add_measurable cantorLex_measurable_lt).comp (a.eval.prodMk b.eval)

def scale {f : P → Values s} (a : Recorded f) (z : P → ℤ) (hz : Measurable z) :
    Recorded (fun x => z x • f x) where
  lev := a.lev
  lev_meas := a.lev_meas
  pos := a.pos
  bound x := atLevel_zsmul (a.pos x) (a.bound x) (z x)
  eval := (codedFinsupp_zsmul_measurable cantorLex_measurable_lt).comp ((hz.comp measurable_fst).prodMk a.eval)

def sub {f g : P → Values s} (a : Recorded f) (b : Recorded g) : Recorded (fun x => f x - g x) := by
  have e : (fun x => f x - g x) = (fun x => f x + (-1:ℤ) • g x) := by
    funext x; rw [neg_one_zsmul,sub_eq_add_neg]
  rw [e]
  exact a.add (b.scale _ measurable_const)

theorem sum_exists {I : Type*} (t : Finset I) (f : I → P → Values s)
    (a : ∀ i ∈ t, Nonempty (Recorded (f i))) :
    Nonempty (Recorded (fun x => ∑ i ∈ t, f i x)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Nonempty.intro (zero (P:=P) (s:=s))
  | insert i t ht ih =>
    obtain ⟨b⟩ := a i (Finset.mem_insert_self _ _)
    obtain ⟨c⟩ := ih (fun k hk => a k (Finset.mem_insert_of_mem hk))
    simpa only [Finset.sum_insert ht] using Nonempty.intro (b.add c)

def casesCountable {I : Type*} [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    {f : I → P → Values s} (a : ∀ i, Recorded (f i)) (idx : P → I) (hm : Measurable idx) :
    Recorded (fun p => f (idx p) p) where
  lev p := (a (idx p)).lev p
  lev_meas := measurable_countable_cases _ hm _ (fun i => (a i).lev_meas)
  pos p := (a (idx p)).pos p
  bound p := (a (idx p)).bound p
  eval := measurable_countable_cases _ (hm.comp measurable_fst) _ (fun i => (a i).eval)

def root {f : P → Values s} (a : Recorded f) (d : ℕ) (hd : 0 < d) : P → Values s :=
  fun x => ⟨levelRoot (a.pos x) hd (f x).val (a.bound x),
    a.lev x*d,Nat.mul_pos (a.pos x) hd,levelRoot_at_level (a.pos x) hd (f x).val (a.bound x)⟩

def rootRecorded {f : P → Values s} (a : Recorded f) (d : ℕ) (hd : 0 < d) :
    Recorded (a.root d hd) where
  lev x := a.lev x*d
  lev_meas := (measurable_of_countable (fun n : ℕ => n*d)).comp a.lev_meas
  pos x := Nat.mul_pos (a.pos x) hd
  bound x := levelRoot_at_level (a.pos x) hd (f x).val (a.bound x)
  eval := levelRoot_jointly_measurable cantorLex_measurable_lt (fun x => (f x).val)
    a.eval a.lev (fun _ => d) a.lev_meas measurable_const a.pos (fun _ => hd) a.bound

theorem root_draw {f : P → Values s} (a : Recorded f) (d : ℕ) (hd : 0 < d) (x : P) :
    d • a.root d hd x = f x :=
  Subtype.ext (levelRoot_scalar_eq (a.pos x) hd (f x).val (a.bound x))

end Recorded
end
end InvariantsUniversality.SuccessiveRoots
#print axioms InvariantsUniversality.SuccessiveRoots.Recorded.rootRecorded
