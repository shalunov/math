import IU1077RecordTask
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

structure Page where
  lvl : Stage
  ready : Eligible lvl
  log : Ledger lvl
  carry : Set Seed
  finite : carry.Finite

variable (q : ℕ → Inquiry)

def agenda (i : ℕ) (w : Page) :=
  w.carry ∪ (seedWords.ball i ∪ ((range fun j : Fin i => sample w.lvl.π j.val) ∪
    ⋃ k ∈ Iic i, range fun j : Fin i =>
      conjBy (q k).1 (sample (w.lvl.π ∘ conjBy (q k).1) j.val)))

theorem agenda_finite (i : ℕ) (w : Page) : (agenda q i w).Finite :=
  w.finite.union ((seedWords.ball_finite i).union ((finite_range _).union
    ((finite_Iic i).biUnion fun _ _ => finite_range _)))

def turn (i : ℕ) (w : Page) : Page :=
  let t := run_record w.ready w.log (q i) (agenda_finite q i w)
  ⟨t.choose,t.choose_spec.choose_spec.2.1,t.choose_spec.choose,agenda q i w,agenda_finite q i w⟩

def pages : ℕ → Page
  | 0 => ⟨origin,initial,emptyLedger,∅,finite_empty⟩
  | n+1 => turn q n (pages n)

abbrev lev (n) := (pages q n).lvl
abbrev recordAt (n) := (pages q n).log

theorem page_step (i : ℕ) :
    (recordAt q i).K ≤ (recordAt q (i+1)).K ∧
      keeps (lev q i) (lev q (i+1)) (agenda q i (pages q i)) ∧
      Handles (recordAt q (i+1)) (q i) := by
  have t := (run_record (pages q i).ready (pages q i).log (q i)
    (agenda_finite q i (pages q i))).choose_spec.choose_spec
  exact ⟨t.1,t.2.2⟩

def levels : Tower Seed where
  N i := (lev q i).N
  normal i := (lev q i).normal
  mono := monotone_nat_of_le_succ (fun i => base_mono _ (page_step q i).1)

def graphs : Tower RecordGroup where
  N i := (recordAt q i).K
  normal i := (recordAt q i).normal
  mono := monotone_nat_of_le_succ (fun i => (page_step q i).1)

abbrev lastLevel : Stage := ⟨(levels q).total,(levels q).totalNormal⟩

def lastRecord : Ledger (lastLevel q) where
  K := (graphs q).total
  normal := (graphs q).totalNormal
  domain x := by
    constructor
    · rintro ⟨i,h⟩
      obtain ⟨z,b⟩ := ((recordAt q i).domain x).mp h
      exact ⟨z,i,b⟩
    rintro ⟨z,i,h⟩
    exact ⟨i,((recordAt q i).domain x).mpr ⟨z,h⟩⟩
  vertical := by
    rintro z ⟨i,h⟩
    exact (recordAt q i).vertical z h

end
end IU1077.Cap.Filling
