import IU885Simulation
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

open Column Machine
variable {p P n m a b c d i j x y r X Y Z U V : M}


def AnswerBit (p X Z i : M) :=
  (i ∈ₘ Z ∧ Runs p X i (num 1)) ∨ (¬i ∈ₘ Z ∧ Runs p X i ∅ₘ)

theorem Bytecode.answer (l : Bytecode X Y p P) (s : Loaded P X i j)
    (q : i ∈ₘ U ↔ j ∈ₘ V) (z : AnswerBit p Y V j) : AnswerBit P X U i :=
  z.imp (fun t => ⟨q.mpr t.1,l.run s (num_ne (by decide : 1 < 4)) t.2⟩)
    (fun t => ⟨mt q.mp t.1,l.run s (num_ne (by decide : 0 < 4)) t.2⟩)

theorem straight (X : M) : Build ∅ₘ (fun P => ∀ i, Loaded P X i i) := by
  apply (Machine.code (M:=M) (num_lt (by decide : 4 < 5)) zero_nat
    (num_nat 1) (num_nat 1) ∅ₘ).map
  intro P z i r t v
  apply (At.start t v).ask z (num_nat 1) v.1
  exact (Classical.em (i ∈ₘ X)).imp (fun h => ⟨h,rfl⟩) (fun h => ⟨h,rfl⟩)

theorem oracle (k : n ∈ₘ ωₘ) (t : Apart X Y n) (u : Computes Y Z) : Computes X Z := by
  obtain ⟨p,h,q⟩ := u
  obtain ⟨P,l,o,a⟩ := emit h (alter_probe k t) (straight X)
  exact ⟨P,l,fun i b => a.answer (o i) Iff.rfl (q _ b)⟩

def Override (X Z n P : M) := AnswerBit P X Z n ∧ ∀ i, i ≠ n → Loaded P X i i

theorem override (k : n ∈ₘ ωₘ) (X Z : M) : Build ∅ₘ (Override X Z n) := by
  classical
  let z := if n ∈ₘ Z then (num 1 : M) else ∅ₘ
  have kz : z ∈ₘ num 5 := by
    unfold z
    split
    · exact num_lt (by decide : 1 < 5)
    exact num_lt (by decide : 0 < 5)
  refine link (L:=fun m P => Guard n ∅ₘ m (num 1) ∅ₘ P)
    (R:=fun m P => CodeAt P m z ∅ₘ ∅ₘ ∅ₘ)
    (fun _ j => guards _ k _ _ _ _ j (num_nat 1) zero_nat)
    (fun m _ => Machine.code kz zero_nat zero_nat zero_nat m) ?_
  intro m _ P d e
  obtain ⟨r,w,y⟩ := initial_regs n k
  have a := ((d X n r n (At.start w y) y.1).1 rfl).finish e
  refine ⟨?_,fun i b s w' y' => (d X i s i (At.start w' y') y'.1).2 b⟩
  by_cases f : n ∈ₘ Z
  · exact .inl ⟨f,by simpa only [z,ite_eq_left f] using a⟩
  exact .inr ⟨f,by simpa only [z,ite_eq_right f] using a⟩

theorem output_bit (k : n ∈ₘ ωₘ) (t : Apart X Y n) (u : Computes Z Y) : Computes Z X := by
  obtain ⟨p,h,q⟩ := u
  obtain ⟨P,l,⟨o,b⟩,a⟩ := emit h (simple_probe Z) (override k Z X)
  refine ⟨P,l,fun i m => ?_⟩
  by_cases f : i = n
  · subst i
    exact o
  exact a.answer (b i f) (t i m f) (q _ m)
