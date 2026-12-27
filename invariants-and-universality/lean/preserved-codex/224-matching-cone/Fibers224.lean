import Packing224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
variable {E o y F : M.obj}
open IU224 (Action Preserves Layout UF Witness orbits out)
variable {i j t v s w p q h B C : M.obj}
variable {n k l : N M} {A₀ Δ Z : M.obj}

open IU823FO.Machine

def codeOf (M : Model.{u}) (e t : M.obj) (n : N M) :=
  history (fun i => serial M e (read M t i.v)) (fun i => serial M e (read M t i.v)) n

def CodeAt (M : Model.{u}) (e F : M.obj) (c : N M) :=
  ∃ t, RunsThrough M F t (card M F) ∧
    (∀ i j, i < card M F → j < card M F → read M t i.v = read M t j.v → i = j) ∧
    codeOf M e t (card M F) = c

def Best (M : Model.{u}) (e F t : M.obj) :=
  RunsThrough M F t (card M F) ∧
  (∀ i j, i < card M F → j < card M F → read M t i.v = read M t j.v → i = j) ∧
  Smallest (CodeAt M e F) (codeOf M e t (card M F))

theorem coD {x : Γ → M.obj} {n : Γ → N M} (u : V A x) (v : Num A n) :
    Num A (fun t => codeOf M e (x t) (n t)) := by
  unfold codeOf serial
  apply Num.history <;> try exact v
  all_goals unfold FnV; fu

macro "fib224" : tactic => `(tactic| repeat' first
  | with_reducible apply coD | with_reducible apply d_card | fc1)

theorem bestD {x y : Γ → M.obj} (u : V A x) (v : V A y) :
    D A (fun z => Best M e (x z) (y z)) := by
  unfold Best Smallest CodeAt RunsThrough; fib224

def book (M : Model.{u}) (e F : M.obj) :=
  array M M.omega fun i => pick M.empty fun z => ∃ t, Best M e F t ∧ read M t i = z

theorem bookD {x : Γ → M.obj} (u : V A x) :
    V A (fun z => book M e (x z)) := by
  unfold book array ArrayOf
  repeat' first | with_reducible apply bestD | with_reducible apply V.pick | fc1
  all_goals place224

theorem best_exists (fin : FiniteIn M F) (e : M.obj) : ∃ t, Best M e F t := by
  obtain ⟨t,h,u⟩ := size_bijection (card_spec fin)
  obtain ⟨c,p⟩ := least (P:=CodeAt M e F) (by unfold CodeAt RunsThrough; fib224)
    ⟨_,t,h,u,rfl⟩
  obtain ⟨v,s,w,rfl⟩ := p.1
  exact ⟨v,s,w,p⟩

theorem book_spec (q : Numbered M I e) (h : Head M I F) :
    RunsThrough M F (book M e F) (card M F) ∧
    ∀ i j, i < card M F → j < card M F →
      read M (book M e F) i.v = read M (book M e F) j.v → i = j := by
  obtain ⟨t,l⟩ := best_exists h.2 e
  have d : V (base M) (fun i => pick M.empty fun z => ∃ t, Best M e F t ∧ read M t i = z) := by
    apply V.pick; exact V.const _
    repeat' first | with_reducible apply bestD | fc1
  have a (i : N M) (hi : i < card M F) : read M (book M e F) i.v = read M t i.v := by
    unfold book; rw [array_read (array_spec d) i.ok]
    apply pick_spec (p:=fun z => ∃ t, Best M e F t ∧ read M t i.v = z) ⟨t,l,rfl⟩
    rintro _ ⟨s,k,rfl⟩
    have u (w) : Inside (fun i => serial M e (read M w i.v)) :=
      graph_exists (by unfold serial; fo)
    exact serial_unique q (h.1 _ ((k.1 _).mpr ⟨i,hi,rfl⟩)) (h.1 _ ((l.1 _).mpr ⟨i,hi,rfl⟩))
      (((history_exact (u s) (u s) (u t) (u t) _).mp (k.2.2.eq l.2.2) i hi).1)
  exact ⟨fun z => (l.1 z).trans (exists_congr fun i => and_congr_right fun hi => by rw [a i hi]),
    fun i j hi hj v => l.2.1 i j hi hj (by rwa [← a i hi,← a j hj])⟩

end Joined224
