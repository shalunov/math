import Ranking922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

namespace Numerical

open JPCube.Effective (Ar Fn RealVar)
open Computable
open JPCube.Effective (least least_spec)
open Encodable (encode)

abbrev Query := ℕ × ℕ × ℕ

def mark (b : Bool) (a : Query) :=
  ∃ z, Witness a.1 (probe (pair a.2.1 a.2.2)) b z

theorem mark_proj (b : Bool) :
    IU923.proj (fun a : Query => probe (encode a)) (mark b) :=
  ((taggedEval b).comp (fun a : Query => (probe (pair a.2.1 a.2.2),a.1))).recode
    (.pair .snd .fst) (by rintro ⟨n,i,j⟩ k; simp [IU923.natTag,IU923.pairB,probe,
      Encodable.encode_prod_val])

theorem mark_low (b : Bool) : Low (mark b) := by
  obtain ⟨O,ho,hs,hc⟩ := IU923.oracle_of_proj (mark_proj b)
  obtain ⟨r,_,h⟩ := hc id
  exact ⟨O,ho,fun a => ⟨fun g => ⟨r,h a g⟩,fun ⟨s,g⟩ => hs s a g⟩⟩

def Names (n : ℕ) (x : X) :=
  Valid n ∧ ∀ i s, Holds n (probe (pair i s)) ↔ x i = s

def Good (n : ℕ) := ∃ x, Names n x

noncomputable def read (n : ℕ) : X := fun i => least (fun s => Holds n (probe (pair i s)))

theorem Names.value {n : ℕ} {x : X} (h : Names n x) : read n = x := by
  funext i
  exact ((h.2 i _).mp (least_spec (p := fun s => Holds n (probe (pair i s))) ⟨x i,(h.2 i _).mpr rfl⟩)).symm

theorem named {n : ℕ} (h : Good n) : Names n (read n) := by
  obtain ⟨x,hx⟩ := h
  rw [hx.value]
  exact hx

theorem good_high : High Good := by
  have p : High (fun n => Valid n ∧ ∀ i, ∃ s, ¬mark false (n,i,s) ∧
      ∀ j, mark true (n,i,j) → s = j) := by
    apply (high_index.mpr indexed_valid).and
    apply High.all
    apply High.ex
    apply ((mark_low false).neg.sub ((fst.comp fst).pair ((snd.comp fst).pair snd))).and
    apply High.all
    apply High.imp
    · exact (mark_low true).sub
        ((fst.comp (fst.comp fst)).pair ((snd.comp (fst.comp fst)).pair snd))
    exact High.atom (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).computablePred
  apply p.iff
  intro n
  constructor
  · rintro ⟨hn,a⟩
    choose x hx hu using a
    refine ⟨x,hn,fun i j => ⟨fun h => hu i j ((positive hn _).mp h),fun h => ?_⟩⟩
    rw [← h]
    exact of_not_not fun m => hx i ((negative hn _).mp m)
  rintro ⟨x,h⟩
  exact ⟨h.1,fun i => ⟨x i,fun g => (negative h.1 _).mpr g ((h.2 i _).mpr rfl),
    fun j g => (h.2 i j).mp ((positive h.1 _).mpr g)⟩⟩

theorem digit_iff {n : ℕ} (g : Good n) (i j : ℕ) :
    mark true (n,i,j) ↔ read n i = j :=
  ((positive (named g).1 _).symm).trans ((named g).2 i j)

structure Trace where
  O : RealVar → Query → Prop
  ar : Ar O
  sound : ∀ r a, O r a → mark true a
  full : ∀ b, ∃ r, IU923.tape 0 r = b ∧ ∀ a, mark true a → O r a

theorem trace_exists : Nonempty Trace := by
  obtain ⟨O,h,a,b⟩ := IU923.oracle_of_proj (mark_proj true)
  exact ⟨O,h,a,b⟩

namespace Trace

variable (t : Trace)

def done (r : RealVar) (n : ℕ) := ∀ i, ∃ s, t.O r (n,i,s)

noncomputable def out (r : RealVar) (n : ℕ) : X :=
  fun i => least (fun s => t.O r (n,i,s))

theorem complete {r : RealVar} (h : ∀ a, mark true a → t.O r a) {n : ℕ} (g : Good n) :
    t.done r n := fun i => ⟨_,h _ ((digit_iff g i _).mpr rfl)⟩

theorem correct {n : ℕ} (g : Good n) {r : RealVar} (a : t.done r n) : t.out r n = read n := by
  funext i
  exact ((digit_iff g _ _).mp (t.sound r _ (least_spec (a i)))).symm

theorem done_ar : Ar t.done := by
  unfold done
  apply Ar.all
  apply Ar.ex
  exact t.ar.sub ((fst.comp fst).pair ((snd.comp fst).pair snd))

theorem out_fn : Fn (fun r (p : ℕ × ℕ) => t.out r p.1 p.2) := by
  unfold out
  apply Fn.least
  exact t.ar.sub ((fst.comp fst).pair ((snd.comp fst).pair snd))

end Trace

theorem point_iff (x : X) :
    TypicalConstantSelection.Hyperarithmetic x ↔ ∃ n, Names n x := by
  constructor
  · intro h
    have g := hyp_graph (IU923.Basis.of_digits h.1)
    have d : delta (fun a _ => x (a 0).unpair.1 = (a 0).unpair.2) :=
      ⟨nat_analytic (sigma_prefix g.1),nat_analytic (sigma_prefix g.2)⟩
    obtain ⟨n,v,f⟩ := unary (P := fun a => x (a 0).unpair.1 = (a 0).unpair.2) d
    exact ⟨n,v,fun i j => by simpa only [probe,unpair_pair] using f (probe (pair i j))⟩
  rintro ⟨n,g⟩
  have a : Low (fun j : ℕ => x j.unpair.1 = j.unpair.2) := by
    apply ((mark_low true).sub ((const n).pair Primrec.unpair.to_comp)).iff
    intro i
    rw [← g.value]
    exact digit_iff ⟨x,g⟩ _ _
  exact hyp_point (IU923.hyp_of_graph_proj (IU923.proj_of_sigma11 a))

end Numerical
end IU922
