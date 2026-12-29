import RR.ModelEvery
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

theorem Test.either (p : Test P) (q : Test Q) :
    Test (fun i x => P i x ∨ Q i x) := by
  let a : Check (Null M) (fun z => hi z = 0) := Check.eq ident.right (kon 0)
  let F := fun i (j : N M) x => (j = 0 → P i x) ∧ (¬j = 0 → Q i x)
  apply (Test.ex (F:=F)
    ((Test.unless a (p.pre ident.left)).both (Test.unless a.neg (q.pre ident.left)))).congr
  intro i x
  constructor
  · rintro ⟨j,v,u⟩
    exact (Classical.em (j = 0)).imp v u
  rintro (u|v)
  · exact ⟨0,fun _ => u,fun e => (e rfl).elim⟩
  exact ⟨1,fun e => (nz e).elim,fun _ => v⟩

theorem Test.pull (p : Op M) {A : N M → Real M → Real M}
    (d : Test (fun q x => bit (A (lo q) x) (hi q) = 1)) (u : Computes (Null M) a) :
    Test (fun i x => bit (run p (A i x)) (a i) = 1) := by
  let F := fun i w x => Fires p (A i x) (a i) w
  apply Test.congr (P:=fun i x => ∃ w, F i w x) _ (fun i x => (run_spec _ _ _).symm)
  apply Test.ex (F:=F)
  have k := (u.ap ident.left).pair ident.right
  have l := p.asks.ap k
  apply (test_check (p.test.pre k)).both
  apply Test.every (F:=fun q j x => bit (A (lo q) x) (look (p.need (cp (a (lo q)) (hi q))) j) = 1) _ l.left
  apply (d.pre (ident.left.left.pair ((l.ap ident.left).look ident.right))).congr
  intro i x
  simp only [lo_cp,hi_cp]

theorem Test.at_row (p : Op M) {A : N M → Real M → Real M}
    (d : Test (fun q x => bit (A (lo q) x) (hi q) = 1))
    (u : Computes (Null M) a) (v : Computes (Null M) b) :
    Test (fun i x => bit (applyAt p (a i) (A i x)) (b i) = 1) :=
  (Test.pull p (A:=A) d (u.pair v)).congr fun _ _ => by rw [apply_bit]

theorem Test.exists_op {F : Real M → Real M} (p : Test (fun i x => bit (F x) i = 1)) :
    ∃ d : Op M, run d = F := by
  obtain ⟨d,v⟩ := p
  refine ⟨d,funext fun x => Real.by_mem fun i => ?_⟩
  rw [← bit_one,← bit_one,run_spec]; exact (v _ _).symm

theorem Below.trans {x y z : Real M} (p : Below z y) (q : Below y x) : Below z x := by
  obtain ⟨d,rfl⟩ := p
  obtain ⟨t,rfl⟩ := q
  have v : Test (fun i x => bit (run t x) i = 1) := ⟨t,fun i x => run_spec t x i⟩
  have w := Test.pull d (A:=fun _ => run t) (v.pre ident.right) ident
  obtain ⟨p,h⟩ := w.exists_op (F:=fun x => run d (run t x))
  exact ⟨p,congrFun h x⟩

end Listing
end RR.Internal
