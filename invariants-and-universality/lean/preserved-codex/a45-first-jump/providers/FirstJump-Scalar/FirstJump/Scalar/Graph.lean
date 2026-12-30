import FirstJump.Scalar.Certificate

open Set
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.Chapter8.MissingMass (join split split_join)
open RR.Enum RR.Binary
open scoped Classical
namespace FirstJump.Scalar
noncomputable section
local notation "R" => ActualTotalRecursiveIn

/-- The graph on a single tape, using the monograph's interleaving r ⊕ (w ⊕ m). -/
def graph : Set Tape := {y | Rel (split y).1 (split (split y).2).1 (split (split y).2).2}

theorem graph_iff (r w m : Tape) : join (r,join (w,m)) ∈ graph ↔ Rel r w m := by
  simp [graph,split_join]

def exception (y : Tape) (n : ℕ) :=
  apart (split y).1 (split (split y).2).1 (split (split y).2).2 n

theorem exception_reads (n : ℕ) : Reads (4*n) (fun y => exception y n) := by
  intro y z e
  apply (apart_prefix (r:=(split y).1) (r':=(split z).1)
    (w:=(split (split y).2).1) (w':=(split (split z).2).1)
    (m:=(split (split y).2).2) (m':=(split (split z).2).2) (n:=n)
    (fun i hi => e (2*i) (by omega))
    (fun i hi => e (2*(2*i)+1) (by omega))
    (fun i hi => e (2*(2*i+1)+1) (by omega))).mp

theorem num_read {O : Set (ℕ →. ℕ)} {a n f : ℕ → ℕ}
    (ha : R O a) (hn : R O n) (hf : R O f) :
    R O (fun i => num (fun j => (a i).testBit (f j)) (n i)) :=
  loop (fun k u => num (fun j => k.testBit (f j)) u)
    (fun k u v => 2*v + tapeNat k.testBit (f u)) .zero
    (.sum (product (.const 2) (projR .right)) (digit_r .left (hf.comp (projL .right))))
    (fun _ _ => rfl) ha hn

theorem exception_check {O : Set (ℕ →. ℕ)} {a n : ℕ → ℕ}
    (ha : R O a) (hn : R O n) : Check O (fun i => exception (a i).testBit (n i)) := by
  have p : R O (fun i => 2*i) := product (.const 2) .id
  have q := p.sum (.const 1)
  exact failGrid_check (twoPow hn) (num_read ha hn (p.comp p)) (num_read ha hn (p.comp q))
    (num_read ha hn (q.comp p)) (num_read ha hn (q.comp q))

theorem graph_effectively_closed :
    ∃ f : ℕ →. ℕ, Nat.RecursiveIn ∅ f ∧ ∀ k, oracleEnumeratedLevel f k = graphᶜ := by
  let P := fun (_ N : ℕ) (y : Tape) => ∃ n, 4*n = N ∧ exception y n
  have hp : ReadCode ∅ P := by
    constructor
    · rintro _ _ y z e ⟨n,rfl,h⟩
      exact ⟨n,rfl,exception_reads n y z e h⟩
    intro k N a _ hN ha
    unfold P
    apply semi_ex
    exact semi_check ((Check.eq (product (.const 4) .right) (hN.comp .left)).and
      (exception_check (ha.comp .left) .right))
  obtain ⟨f,hf,e⟩ := enumerate_in hp
  refine ⟨f,hf,fun k => ?_⟩
  rw [e]
  ext y
  simp only [mem_ofPred_eq,P,graph,mem_compl_iff,apart_exact,exception]
  exact ⟨fun ⟨_,n,_,h⟩ => ⟨n,h⟩,fun ⟨n,h⟩ => ⟨4*n,n,rfl,h⟩⟩

theorem graph_enumerates (x : Tape) : Enumerates x (fun _ => graphᶜ) := by
  obtain ⟨f,hf,e⟩ := graph_effectively_closed
  exact ⟨f,RR.Separation.weaken hf _,e⟩

end
end FirstJump.Scalar
