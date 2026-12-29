import RR.ModelPositivePull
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

def record (t : N M) := tape (fun i => if Mask t i then 1 else 0)
theorem recordD {t : Γ → N M} (v : Num A t) : RV A (fun z => record (t z)) :=
  FnV.tape (Num.cond (maskD v.up (Num.norm (V.last _))) (Num.const _) (Num.const _))
theorem record_spec (t i : N M) : bit (record t) i = 1 ↔ Mask t i := by
  have q : Inside (fun i => if Mask t i then (1 : N M) else 0) :=
    graph_exists (Num.cond (maskD (Num.const t) (Num.norm (V.root M))) (Num.const _) (Num.const _))
  by_cases p : Mask t i <;> simp only [record,q.bit_tape,p,ite_true,ite_false,b1,b0,Ne.symm nz]
theorem maskPC (u : Computes (Null M) a) (v : Computes (Null M) b) :
    Check (Null M) (fun i => Mask (a i) (b i)) :=
  (Check.lt v u.left).both (Check.eq (u.look v) (kon 0)).neg
theorem test_record (u : Computes (Null M) a) (v : Computes (Null M) b) :
    Test (fun i _ => bit (record (a i)) (b i) = 1) :=
  (test_check (maskPC u v)).congr fun _ _ => (record_spec _ _).symm

/-- All entries of the finite mask have positive support in that same
mask. No well-foundedness or minimality claim is part of this definition. -/
def Post (p : Op M) (t : N M) :=
  ∀ i, Mask t i → bit (run p (record t)) i = 1
def Live (p : Op M) (i : N M) := ∃ t, Post p t ∧ Mask t i
def fixed (p : Op M) := tape (fun i => if Live p i then 1 else 0)

theorem postD (p : Op M) : LocalPred M (Post p) := by
  intro Γ A i u
  apply D.allN
  let j := Num.norm (V.last A)
  exact (maskD u.up j).imp ((bitD (runD p (recordD u.up)) j).eq (Num.const _))

theorem liveD (p : Op M) : LocalPred M (Live p) := by
  intro Γ A i v
  apply D.exN
  let j := Num.norm (V.last A)
  exact (postD p j).and (maskD j v.up)

theorem fixed_spec (p : Op M) (i : N M) : bit (fixed p) i = 1 ↔ Live p i := by
  have q : Inside (fun i => if Live p i then (1 : N M) else 0) :=
    graph_exists (Num.cond (liveD p (Num.norm (V.root M))) (Num.const _) (Num.const _))
  by_cases h : Live p i <;> simp only [fixed,q.bit_tape,h,ite_true,ite_false,b1,b0,Ne.symm nz]

theorem test_post (p : Op M) (v : Computes (Null M) a) :
    Test (fun i _ => Post p (a i)) := by
  let F := fun i j (_ : Real M) => Mask (a i) j → bit (run p (record (a i))) j = 1
  have d : Test (fun i => F (lo i) (hi i)) := by
    apply Test.unless (maskPC (v.ap ident.left) ident.right)
    exact Test.pull p (A:=fun i _ => record (a (lo i)))
      (test_record (v.ap ident.left.left) ident.right) ident.right
  exact (Test.every (F:=F) d v.left).congr fun _ _ =>
    ⟨fun h i t => h i t.1 t,fun h i _ => h i⟩

theorem test_fixed (p : Op M) (v : Computes (Null M) a) :
    Test (fun i _ => bit (fixed p) (a i) = 1) := by
  apply Test.congr (P:=fun i _ => Live p (a i)) _ (fun _ _ => (fixed_spec _ _).symm)
  exact Test.ex (F:=fun i j _ => Post p j ∧ Mask j (a i))
    ((test_post p ident.right).both (test_check (maskPC ident.right (v.ap ident.left))))

end Listing
end RR.Internal
