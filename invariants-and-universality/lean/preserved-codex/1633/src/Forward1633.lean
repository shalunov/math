import Trace1633
import CCC1633
import RealCount1633
import Pull1633

/-! §16.3.3. Putting the fixed tests together. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1633
open Cardinal IU1631 EastonGround
universe u
variable {E I : Type u} {X : I → Type u} {π : ∀ i, E → X i}
  {κ : Cardinal.{u}} {F : (I → Color κ) → Color κ}
  {e : Color κ → Option (Record I κ)}

namespace Cond
variable [Finite I]

theorem chain (F : (I → Color κ) → Color κ) (e : Color κ → Option (Record I κ)) :
    DeltaCount.ChainCondition (Order.succ ℵ₀) (@SparseNames.Compatible (Cond F e) _) :=
  finite_ccc (fun p => p.data.pos) (fun p => p.data.bits) Cond.func compatible

theorem ccc (F : (I → Color κ) → Color κ) (e : Color κ → Option (Record I κ)) :
    CCC (Algebra F e) := by
  intro A hA
  exact le_aleph0_iff_set_countable.mp
    (Order.lt_succ_iff.mp (ro_cc (chain F e) A hA.1 hA.2))

theorem density (F : (I → Color κ) → Color κ) (e : Color κ → Option (Record I κ))
    (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) : DensityLE (Algebra F e) κ := by
  refine ⟨Set.range (@condition (Cond F e) _),mk_range_le.trans (size hκ hp),?_⟩
  intro b hb
  obtain ⟨p,hp'⟩ := exists_below hb
  exact ⟨condition p,⟨p,rfl⟩,positive p,hp'⟩

theorem readNice (F : (I → Color κ) → Color κ) (he : Function.Surjective e)
    (b : Algebra F e) : ∃ d : ℕ → ℕ → Color κ, b = ⨆ n, ⨆ k, value F e n (d n k) :=
  enumerateNice (chain F e) (value F e) (padded F he) (represented he) b

/-- The name of this particular test is determined by F and the roster
before the quantifier over all names for the final target. -/
theorem universal (hg : Ground π F) (he : Function.Surjective e) :
    Universal π (combined (test F e)) :=
  combined_universal hg (real F e) (value F e) (test F e) (trace F e) (readNice F he)

end Cond

theorem forward [Finite I] (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ) (hg : Ground π F) :
    WithFSigma π κ := by
  obtain ⟨e,he⟩ := Record.roster (I := I) hκ hp
  let p := Classical.arbitrary (Cond F e)
  let : Nontrivial (Cond.Algebra F e) := ⟨⟨condition p,⊥,positive p⟩⟩
  have hc := Cond.ccc F e
  have hd := Cond.density F e hκ hp
  have tr := (((exactTransfer κ hκ).1 (Cond.Algebra F e)).2.2 hd).2 hc hp
  have hfs := combined_fsigma (Cond.test_fsigma F e)
  exact ⟨Cond.Algebra F e,inferInstance,inferInstance,hc,hd,
    ⟨tr.cardinals κ le_rfl, Cond.lower F e, upper hκ hp hd hc⟩,
    combined (Cond.test F e),fsigma_ext hfs,hfs,Cond.universal hg he⟩

end IU1633
end

#print axioms IU1633.Cond.chain
#print axioms IU1633.Cond.density
#print axioms IU1633.Cond.readNice
#print axioms IU1633.Cond.universal
#print axioms IU1633.forward
