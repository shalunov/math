import FirstJump.Scalar.Internal

/-! Independent receiving signatures using the public native tape, mass,
Borel code and oracle-machine types. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Scalar.Internal.Receipt
universe u
variable {M : Model.{u}}
open Classical RR.Internal.Rounding RR.Internal.Cubical
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
variable {X Z R O U : Real M} {ℓ : N M} {α : Fn M}

def K (d : N M) := eight M ⊠ d ⊠ d ⊠ d
def N8 (d s t b : N M) := b ⊠ K d ⊞ b ⊠ (d ∸ b) ⊠ (s ⊠ d ⊞ b ⊠ t)
def Matches (R X Y : Real M) :=
  ∀ n, let d := pow n
       let s := rank (evenTape R) n
       let t := rank (oddTape R) n
       let b := rank X n
       let y := rank Y n
       N8 d s t b ≤ S y ⊠ K d ∧ y ⊠ K d ≤ N8 d (S s) (S t) (S b)

theorem literal (R X Y : Real M) :
    Matches R X Y ↔ Internal.Graph (evenTape R) (oddTape R) X Y := by
  simp only [Matches,N8,K,Internal.Graph,Cell,Box,numerator,offset,weight,scale_eq]

theorem fair (P Q : Real M → Prop) (p : Region M P) (q : Region M Q) (n : N M) :
    size (fun r => P (evenTape r) ∧ Q (oddTape r)) (ev n) = size P n ⊠ size Q n :=
  independent_counts p q n

def Cost (U : Real M) (j p q : N M) := ∀ n, charge U j n ⊠ q ≤ pow n ⊠ p

theorem law (h : triple (1:N M) ≤ ℓ)
    (u : ∀ n, pow n ≤ S (rank X n) ⊠ ℓ ∧ pow n ≤ (pow n ∸ rank X n) ⊠ ℓ) (U : Real M) :
    ∃ B : Real M,
      (∀ j p q, Cost U j p q → Cost B j (eight M ⊠ ℓ ⊠ ℓ ⊠ p) ((ℓ ∸ 1) ⊠ q)) ∧
      ∀ k, ∃ E : Real M, Bound E k ∧ ∀ r, ¬ OpenAt E k r →
        NonDyadic (transform r X) ∧ ∀ j, OpenAt B j r ↔ OpenAt U j (transform r X) := by
  obtain ⟨B,_,b,e⟩ := marginal h u U
  exact ⟨B,b,e⟩

theorem pair_law (x : Interior X) (z : Interior Z) (h : Separated X Z ∨ Separated Z X)
    (U : Real M) :
    ∃ B : Real M, (∃ n, 0 < absDet X Z n) ∧
      (∀ j p q n, Cost U j p q → 0 < absDet X Z n →
        Cost B j (K (pow n) ⊠ K (pow n) ⊠ p) (absDet X Z n ⊠ q)) ∧
      ∀ k, ∃ E : Real M, Bound E k ∧ ∀ r, ¬ OpenAt E k r →
        NonDyadic (transform r X) ∧ NonDyadic (transform r Z) ∧
        ∀ j, OpenAt B j r ↔ OpenAt U j (join (transform r X) (transform r Z)) := by
  obtain ⟨B,_,v,a,e⟩ := joint x z h U
  refine ⟨B,v,fun j p q n u w => ?_,e⟩
  unfold K
  rw [← scale_eq]
  exact a j p q n u w

def Min (W : Real M) (j : N M) (Y : Real M) := ¬OpenAt W j Y ∧
  ∀ Z, ¬ OpenAt W j Z → ¬ ∃ i, Agree Z Y i ∧ bit Z i = 0 ∧ bit Y i = 1

theorem fixed (v : TLe R O) (a : Computes (bit O) α) (u : Enumerates α U) :
    ∃ β : Fn M, ∃ W, Computes (bit O) β ∧ Enumerates β W ∧
      (∀ j X, ¬ OpenAt W j X ↔ ∃ Y, ¬ OpenAt U j Y ∧ Matches R X Y) ∧
      ∀ j Y, MartinLof O Y → Min U j Y →
        ∃ X, transform R X = Y ∧ MartinLof O X ∧ Min W j X ∧
          (∀ Z, Matches R Z Y → Z = X) ∧ (∀ V, Matches R X V → V = Y) := by
  obtain ⟨β,W,c,d,e,k⟩ := minimum_pullback v a u
  refine ⟨β,W,c,d,fun j X => by simp only [literal,e],fun j Y p h => ?_⟩
  obtain ⟨X,r,m,_,l,b,z,_⟩ := k j Y p h
  exact ⟨X,r,m,l,fun _ t => b _ ((literal _ _ _).mp t),fun _ t => z _ ((literal _ _ _).mp t)⟩

theorem borel (M : Model.{u}) : ∃ G : M.obj, ∃ C : Real M, Borel G C ∧ ∀ r X Y,
    Rel G (join r X) Y ↔ transform r X = Y := transform_borel M

end FirstJump.Scalar.Internal.Receipt
#check FirstJump.Scalar.Internal.Receipt.literal
#print axioms FirstJump.Scalar.Internal.Receipt.literal
#check FirstJump.Scalar.Internal.Receipt.fair
#print axioms FirstJump.Scalar.Internal.Receipt.fair
#check FirstJump.Scalar.Internal.Receipt.law
#print axioms FirstJump.Scalar.Internal.Receipt.law
#check FirstJump.Scalar.Internal.Receipt.pair_law
#print axioms FirstJump.Scalar.Internal.Receipt.pair_law
#check FirstJump.Scalar.Internal.Receipt.fixed
#print axioms FirstJump.Scalar.Internal.Receipt.fixed
#check FirstJump.Scalar.Internal.Receipt.borel
#print axioms FirstJump.Scalar.Internal.Receipt.borel
#check FirstJump.Scalar.Internal.two_sided
#print axioms FirstJump.Scalar.Internal.two_sided
#check FirstJump.Scalar.Internal.determinant_identity
#print axioms FirstJump.Scalar.Internal.determinant_identity
#check FirstJump.Scalar.Internal.homogeneous
#print axioms FirstJump.Scalar.Internal.homogeneous
#check FirstJump.Scalar.Internal.det_precision
#print axioms FirstJump.Scalar.Internal.det_precision
#check FirstJump.Scalar.Internal.det_grow
#print axioms FirstJump.Scalar.Internal.det_grow
#check FirstJump.Scalar.Internal.outer_det_grow
#print axioms FirstJump.Scalar.Internal.outer_det_grow
#check FirstJump.Scalar.Internal.independent_counts
#print axioms FirstJump.Scalar.Internal.independent_counts
#check FirstJump.Scalar.Internal.marginal_count
#print axioms FirstJump.Scalar.Internal.marginal_count
#check FirstJump.Scalar.Internal.joint_count
#print axioms FirstJump.Scalar.Internal.joint_count
#check FirstJump.Scalar.Internal.marginal_law
#print axioms FirstJump.Scalar.Internal.marginal_law
#check FirstJump.Scalar.Internal.joint_law
#print axioms FirstJump.Scalar.Internal.joint_law
#check FirstJump.Scalar.Internal.OneLaw.exact
#print axioms FirstJump.Scalar.Internal.OneLaw.exact
#check FirstJump.Scalar.Internal.TwoLaw.exact
#print axioms FirstJump.Scalar.Internal.TwoLaw.exact
#check FirstJump.Scalar.Internal.OneLaw.strip_bound
#print axioms FirstJump.Scalar.Internal.OneLaw.strip_bound
#check FirstJump.Scalar.Internal.TwoLaw.abs_density
#print axioms FirstJump.Scalar.Internal.TwoLaw.abs_density
#check FirstJump.Scalar.Internal.OneLaw.ae
#print axioms FirstJump.Scalar.Internal.OneLaw.ae
#check FirstJump.Scalar.Internal.TwoLaw.ae
#print axioms FirstJump.Scalar.Internal.TwoLaw.ae
#check FirstJump.Scalar.Internal.dyadic_null
#print axioms FirstJump.Scalar.Internal.dyadic_null
#check FirstJump.Scalar.Internal.atom_thin
#print axioms FirstJump.Scalar.Internal.atom_thin
#check FirstJump.Scalar.Internal.strip_exists
#print axioms FirstJump.Scalar.Internal.strip_exists
#check FirstJump.Scalar.Internal.transform_borel
#print axioms FirstJump.Scalar.Internal.transform_borel
#check FirstJump.Scalar.Internal.transformD
#print axioms FirstJump.Scalar.Internal.transformD
#check FirstJump.Scalar.Internal.transform_graph
#print axioms FirstJump.Scalar.Internal.transform_graph
#check FirstJump.Scalar.Internal.coded_graph
#print axioms FirstJump.Scalar.Internal.coded_graph
#check FirstJump.Scalar.Internal.onto
#print axioms FirstJump.Scalar.Internal.onto
#check FirstJump.Scalar.Internal.total_image
#print axioms FirstJump.Scalar.Internal.total_image
#check FirstJump.Scalar.Internal.separation_forward
#print axioms FirstJump.Scalar.Internal.separation_forward
#check FirstJump.Scalar.Internal.separation_reverse
#print axioms FirstJump.Scalar.Internal.separation_reverse
#check FirstJump.Scalar.Internal.least_pullback
#print axioms FirstJump.Scalar.Internal.least_pullback
#check FirstJump.Scalar.Internal.image_charge
#print axioms FirstJump.Scalar.Internal.image_charge
#check FirstJump.Scalar.Internal.compact_projection
#print axioms FirstJump.Scalar.Internal.compact_projection
#check FirstJump.Scalar.Internal.emitPC
#print axioms FirstJump.Scalar.Internal.emitPC
#check FirstJump.Scalar.Internal.emit_charge
#print axioms FirstJump.Scalar.Internal.emit_charge
#check FirstJump.Scalar.Internal.effective_pullback
#print axioms FirstJump.Scalar.Internal.effective_pullback
#check FirstJump.Scalar.Internal.random_preimage
#print axioms FirstJump.Scalar.Internal.random_preimage
#check FirstJump.Scalar.Internal.random_nondyadic
#print axioms FirstJump.Scalar.Internal.random_nondyadic
#check FirstJump.Scalar.Internal.random_minimum
#print axioms FirstJump.Scalar.Internal.random_minimum
#check FirstJump.Scalar.Internal.joined_minimum
#print axioms FirstJump.Scalar.Internal.joined_minimum
#check FirstJump.Scalar.Internal.closed_minimum
#print axioms FirstJump.Scalar.Internal.closed_minimum
#check FirstJump.Scalar.Internal.minimum_pullback
#print axioms FirstJump.Scalar.Internal.minimum_pullback
#check FirstJump.Scalar.Internal.marginal
#print axioms FirstJump.Scalar.Internal.marginal
#check FirstJump.Scalar.Internal.joint
#print axioms FirstJump.Scalar.Internal.joint
