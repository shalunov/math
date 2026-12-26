import IUIndex1075

/-! One fixed real codes the source multiplication and the shifts on fair bits. -/
namespace IU1075.Source
open Filter MeasureTheory MulAction Set
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.Chapter8.DiagonalEvaluation
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open scoped Classical Topology
noncomputable section

def graph (r : Cantor) : Cantor := fun n =>
  decide (enum r n.unpair.1 * enum r n.unpair.2.unpair.1 = enum r n.unpair.2.unpair.2)

theorem graph_cont : Continuous graph := by
  apply continuous_pi
  intro n
  refine continuous_iff_continuousAt.mpr fun r => ?_
  apply (tendsto_const_nhds (x := graph r n)).congr'
  filter_upwards [graph_read r n.unpair.1 n.unpair.2.unpair.1 n.unpair.2.unpair.2] with s h
  simp only [graph,h]

def bits (r : Cantor) (g : Λ r) (u : Cantor) : Cantor :=
  fun n => u (Nat.pair ((enum r).symm (g⁻¹ * enum r n.unpair.1)) n.unpair.2)

theorem bits_inverse (r : Cantor) (g : Λ r) (u : Cantor) : bits r g⁻¹ (bits r g u) = u := by
  funext n
  simp [bits]

def param (z : Cantor) : Cantor := fun n => z (2*n)

def allBits (z : Cantor) : Cantor := fun n =>
  let j := n.unpair.2.unpair
  z (2 * Nat.pair (lookup (param z) n.unpair.1 j.1) j.2 + 1)

theorem allBits_cont : Continuous allBits := by
  have hp : Continuous param := continuous_pi fun i => continuous_apply (2*i)
  apply continuous_pi
  intro n
  refine continuous_iff_continuousAt.mpr fun z => ?_
  let j := n.unpair.2.unpair
  let k := 2 * Nat.pair (lookup (param z) n.unpair.1 j.1) j.2 + 1
  apply ((continuous_apply k : Continuous fun x : Cantor => x k).tendsto z).congr'
  filter_upwards [(hp.tendsto z).eventually (lookup_read (param z) n.unpair.1 j.1)] with s h
  change s k = s (2 * Nat.pair (lookup (param s) n.unpair.1 j.1) j.2 + 1)
  rw [h]

local notation x " ⊕ₜ " y => physicalInterleaveTape x y

theorem bits_row (r u : Cantor) (g : Λ r) :
    physicalTapeReducesTo (bits r g u) (allBits (r ⊕ₜ u)) := by
  let z := allBits (r ⊕ₜ u)
  let O : Set (ℕ →. ℕ) := {physicalTapeOracle z}
  have hor : ActualTotalRecursiveIn O (fun i => (z i).toNat) :=
    Nat.RecursiveIn.oracle _ rfl
  change ActualTotalRecursiveIn O (fun j => (bits r g u j).toNat)
  open ActualTotalRecursiveIn in
    have h := comp hor (pair (const ((enum r).symm g)) ActualTotalRecursiveIn.id)
    convert h using 1
  have hp : param (r ⊕ₜ u) = r := by
    funext n
    simp [param,physicalInterleaveTape]
  funext i
  have he (i k : ℕ) : lookup (param (r ⊕ₜ u)) i k = lookup r i k :=
    congrArg (fun x => lookup x i k) hp
  simp only [Function.comp_apply,z,allBits,Nat.unpair_pair,he]
  simp only [lookup,Equiv.apply_symm_apply]
  have hd (n : ℕ) : (2*n+1)/2 = n := by omega
  simp [bits,physicalInterleaveTape,hd]

theorem code_of_cont {f : Cantor → Cantor} (h : Continuous f) :
    ∃ c, ∀ x, physicalTapeReducesTo (f x) (c ⊕ₜ x) := by
  obtain ⟨c,hc⟩ := prefix_read_single_oracle f (fun _ => univ)
    (fun _ => hasPrefixReads_of_continuousOn _ _ h.continuousOn)
  exact ⟨c,fun x => hc x ⟨0,mem_univ _⟩⟩

theorem fixed_code :
    ∃ code, ∀ b, physicalTapeReducesTo code b → ∀ r,
      physicalTapeReducesTo (graph r) (b ⊕ₜ r) ∧
      ∀ (g : Λ r) (u : Cantor),
        actualTapeDegreeSame (b ⊕ₜ (r ⊕ₜ bits r g u)) (b ⊕ₜ (r ⊕ₜ u)) := by
  obtain ⟨d,hd⟩ := code_of_cont graph_cont
  obtain ⟨c,hc⟩ := code_of_cont allBits_cont
  refine ⟨d ⊕ₜ c,fun b hb r => ⟨physicalTapeReducesTo_trans (hd r)
    (physicalInterleaveTape_least (physicalTapeReducesTo_trans
      (physicalTapeReducesTo_trans (physicalInterleaveTape_left_reduces d c) hb)
        (physicalInterleaveTape_left_reduces b r)) (physicalInterleaveTape_right_reduces b r)),?_⟩⟩
  have step (g : Λ r) (u : Cantor) :
      physicalTapeReducesTo (b ⊕ₜ (r ⊕ₜ bits r g u)) (b ⊕ₜ (r ⊕ₜ u)) := by
    have l := physicalInterleaveTape_left_reduces b (r ⊕ₜ u)
    have t := physicalInterleaveTape_right_reduces b (r ⊕ₜ u)
    refine physicalInterleaveTape_least l (physicalInterleaveTape_least
      (physicalTapeReducesTo_trans (physicalInterleaveTape_left_reduces r u) t)
      (physicalTapeReducesTo_trans (bits_row r u g) (physicalTapeReducesTo_trans (hc _)
        (physicalInterleaveTape_least ?_ t))))
    exact physicalTapeReducesTo_trans
      (physicalTapeReducesTo_trans (physicalInterleaveTape_right_reduces d c) hb) l
  intro g u
  exact ⟨step g u, by simpa only [bits_inverse] using step g⁻¹ (bits r g u)⟩

theorem counterexample_slices {G Q X : Type} [Group G] [Group Q] [Countable G] [Countable Q]
    [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X] [MeasurableConstSMul G X]
    (π : G →* Q) {f : Cantor → X} (mf : Measurable f)
    (hom : ∀ x y, actualTapeDegreeSame x y → f x ∈ orbit G (f y))
    (hf : ThinOnCone f) (hs : ¬ ThinOnCone (fun x => (stabilizer G (f x)).map π)) :
    ∃ a, ∀ b, physicalTapeReducesTo a b →
      let F := projected π (f b)
      ∃ r, (¬ ∃ φ : (Bank.F₂ ⧸ Bank.bank r) →* IUPostPopa.D₀ F, Function.Injective φ) ∧
        physicalTapeReducesTo (Bank.table r) (b ⊕ₜ r) ∧
        physicalTapeReducesTo (graph r) (b ⊕ₜ r) ∧
        let h := fun u => f (b ⊕ₜ (r ⊕ₜ u))
        Measurable h ∧ (∀ y, {u | h u = y}.Countable) ∧
        (∀ᵐ u ∂fairHaar, projected π (h u) ∈ orbit Q F) ∧
        ∀ (g : Λ r) u, h (bits r g u) ∈ orbit G (h u) := by
  obtain ⟨c,hc⟩ := fixed_code
  obtain ⟨a,ha⟩ := choose_parameter π mf hom hf hs
  refine ⟨c ⊕ₜ a,fun b hb => ?_⟩
  intro F
  obtain ⟨r,hr,ht,m,k,p⟩ := ha b
    (physicalTapeReducesTo_trans (physicalInterleaveTape_right_reduces c a) hb)
  obtain ⟨hg,he⟩ := hc b (physicalTapeReducesTo_trans (physicalInterleaveTape_left_reduces c a) hb) r
  exact ⟨r,hr,ht,hg,m,k,p,fun g u => hom _ _ (he g u)⟩

end
end IU1075.Source
