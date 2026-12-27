import YuNative

/-! The internal jump on the same numerical evaluator. It is a real of
the model, uniform in the oracle. It decides each existential query with
a total oracle-computable verifier, including the mass queries below. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8114
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}

namespace Finite
variable {l : Γ → N M}

theorem ruleD (u : RV A x) (a : Num A i) (b : Num A j) (c : Num A k) (d : Num A l) :
    D A (fun z => Rule (x z) (i z) (j z) (k z) (l z)) := by
  let r := view M M.empty
  have y := rulePC (X:=r) Computes.ident.left Computes.ident.right.left
    Computes.ident.right.right.left Computes.ident.right.right.right
  have q : D A (fun z => Rule r (i z) (j z) (k z) (l z)) := by
    simpa only [lo_cp,hi_cp] using y.localPred (a.cp (b.cp (c.cp d)))
  have t := b.lo.eq (Num.const 0)
  apply ((t.imp (d.eq (bitD u c))).and (t.neg.imp q)).congr
  intro z
  by_cases h : lo (j z) = 0
  · simp only [h,Rule,ite_true,true_implies,not_true_eq_false,false_implies,and_true]
  rw [Rule,Rule]
  simp only [h,ite_false,false_implies,not_false_eq_true,true_implies,true_and]

theorem validD (u : RV A x) (a : Num A i) :
    D A (fun z => Verified (x z) (i z)) := by
  apply D.allN; apply D.allN; apply D.allN
  let b := (Num.norm (V.last A)).up.up
  let c := (Num.norm (V.last A.up)).up
  let d := Num.norm (V.last A.up.up)
  exact (rowD a.up.up.up b c d).imp (ruleD u.up.up.up a.up.up.up b c d)
end Finite

def HaltCert (x : Real M) (i t : N M) :=
  Finite.Verified x (lo t) ∧ Finite.Row (lo t) (lo i) (cp (hi i) (hi t)) 0
def Halts (x : Real M) (i : N M) := ∃ t, HaltCert x i t
def jump (x : Real M) := tape (fun i => if Halts x i then 1 else 0)

theorem haltsD (u : RV A x) (a : Num A i) : D A (fun z => Halts (x z) (i z)) := by
  apply D.exN
  let t := Num.norm (V.last A)
  exact (Finite.validD u.up t.lo).and
    (Finite.rowD t.lo a.up.lo (a.up.hi.cp t.hi) (Num.const 0))

theorem jumpD (u : RV A x) : RV A (fun z => jump (x z)) := by
  apply FnV.tape
  exact Num.cond (haltsD u.up (Num.norm (V.last _))) (Num.const _) (Num.const _)

theorem jump_field (M : Model.{u}) : Field (M:=M) (fun x => (jump x).v) := by
  obtain ⟨G,w⟩ := replace (M.power M.omega) ((V.root M).ord (jumpD (RV.view (V.root M))).v)
  refine ⟨G,fun z => (w _).trans ⟨?_,?_⟩⟩
  · rintro ⟨a,m,rfl⟩
    let r : Real M := ⟨a,(M.power_spec _ _).mp m⟩
    exact ⟨r,by change M.ordered r.v (jump (view M r.v)).v = _; rw [view_eq]⟩
  rintro ⟨x,rfl⟩
  exact ⟨x.v,(M.power_spec _ _).mpr x.sub,by rw [view_eq]⟩

theorem jump_spec (x : Real M) (i : N M) : bit (jump x) i = 1 ↔ Halts x i := by
  have h : Inside (fun j => if Halts x j then (1 : N M) else 0) :=
    graph_exists (Num.cond (haltsD (RV.const x) (Num.norm (V.root M))) (Num.const 1) (Num.const 0))
  rw [jump,h.bit_tape]
  by_cases e : Halts x i <;> simp [e,Ne.symm nz]

open Computes
variable {X Y U : Real M}
theorem jump_query {P : N M → N M → Prop}
    (d : Check (bit X) (fun i => P (lo i) (hi i))) :
    Check (bit (jump X)) (fun i => ∃ j, P i j) := by
  obtain ⟨e,v⟩ := Finite.compile d
  apply (Check.eq ((Computes.self (bitIn (jump X))).ap ((kon e).pair ident)) (kon 1)).congr
  intro i
  rw [jump_spec]
  constructor
  · rintro ⟨t,u,g⟩
    rw [lo_cp,hi_cp] at g
    have z := (v _ _).mp ⟨_,u,g⟩
    simp only [lo_cp,hi_cp,zero_test] at z
    exact ⟨_,z⟩
  rintro ⟨j,q⟩
  obtain ⟨t,u,g⟩ := (v (cp i j) 0).mpr (by simp only [lo_cp,hi_cp,zero_test,q])
  exact ⟨cp t j,by simp only [HaltCert,lo_cp,hi_cp]; exact ⟨u,g⟩⟩

theorem read_tape {o : Fn M} (d : Check o (fun i => bit X i = 1)) :
    Computes o (bit X) := by
  apply (d.choose (kon 1) (kon 0)).cong
  intro i
  unfold bit
  by_cases e : M.mem i.v X.v <;> simp [e,Ne.symm nz]

theorem le_jump (x : Real M) : TLe x (jump x) := by
  apply read_tape
  have h := jump_query (P:=fun i _ => bit x i = 1)
    (Check.eq ((Computes.self (bitIn x)).ap ident.left) (kon 1))
  exact h.congr fun _ => ⟨fun ⟨_,t⟩ => t,fun t => ⟨0,t⟩⟩

theorem jump_mono (u : TLe X Y) : TLe (jump X) (jump Y) := by
  have d : Check (bit X) (fun i => HaltCert X (lo i) (hi i)) :=
    (Finite.verifiedPC X ident.right.left).both
      (Finite.rowPC ident.right.left ident.left.left
        (ident.left.right.pair ident.right.right) (kon 0))
  apply read_tape
  exact (jump_query (X:=Y) (P:=HaltCert X) (Computes.trans u d)).congr
    fun i => (jump_spec X i).symm

theorem jump_reaches {c : Fn M} (h : Computes (bit X) c)
    (a : ∀ n, c n = charge U 0 n) :
    Check (bit (jump X)) (fun i => ∃ n, Reaches U 0 (lo i) (hi i) n) := by
  apply jump_query (P:=fun i n => Reaches U 0 (lo i) (hi i) n)
  have d := shiftPC (h.ap ident.right) ident.left.left
  apply (Check.le (shiftPC ident.left.right ident.right) d).congr
  intro i
  simp only [a,Reaches]

theorem jump_names (u : CE X U) : Named (jump X) U := by
  obtain ⟨p,h,v⟩ := u
  have t := jump_reaches (U:=U) h.right (fun i => (v i).2)
  have q : Check (bit (jump X)) (fun i => Grid U (lo i) (hi i)) := by
    apply t.both
    exact (t.pre (ident.left.pair ident.right.succ)).neg.congr fun _ => by simp
  refine ⟨lower U,Computes.search q ?_,fun k => ?_⟩
  · intro i
    have g := min_spec (P:=Grid U i) (fun n => gridD (RV.const _) (Num.const _) n)
      ⟨_,grid_lower U i⟩
    simp only [lo_cp,hi_cp,zero_test]
    exact ⟨g.1,fun j l z => g.2 j l (zero_test.mp z)⟩
  have g := grid_lower U k
  exact ⟨g.1,fun n => (total _ _).resolve_right fun l => g.2 ⟨n,le_of_lt l⟩⟩

theorem one_jump (x : Real M) :
    ∃ U, CE x U ∧ Admissible (jump x) U ∧ Cap U 1 1 ∧
      ∀ r, ¬OpenAt U 0 r → MartinLof x r := by
  obtain ⟨U,_,_,c,b,_,_,_,_,_,z⟩ := universal_first x
  refine ⟨U,c,⟨?_,jump_names c⟩,b,z⟩
  obtain ⟨g,h,t⟩ := c
  exact ⟨g,Computes.trans (le_jump x) h,t⟩

end IU8114
