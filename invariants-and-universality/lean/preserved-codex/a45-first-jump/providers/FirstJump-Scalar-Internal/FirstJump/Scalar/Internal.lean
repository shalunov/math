import FirstJump.Scalar.Internal.Precision

/-! Scalar provider for arbitrary monograph models.
The formulas are expressed as rational cuts on all internal horizons.
Input and output pairs use the actual interleaving operation. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Scalar.Internal
universe u
variable {M : Model.{u}}
open Classical RR.Internal.Rounding RR.Internal.Energy RR.Internal.Cubical
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
variable {Γ : Type u} {A : Ctx M Γ} {i j k l : Γ → N M}
variable {a b c d e f g h m n p q r s t x y z u₀ v₀ : N M}
variable {X Y Z R T W V U : Real M}

variable {ℓ : N M} {O : Real M} {α : Fn M}

theorem marginal (h : triple (1 : N M) ≤ ℓ) (u : Strip ℓ X) (U : Real M) :
    ∃ B : Real M, OneLaw X U B ∧
      (∀ j p q, BoundBy U j p q → BoundBy B j (eight M ⊠ ℓ ⊠ ℓ ⊠ p) ((ℓ ∸ 1) ⊠ q)) ∧
      ∀ k, ∃ E : Real M, Bound E k ∧ ∀ r, ¬ OpenAt E k r →
        NonDyadic (transform r X) ∧ ∀ j, OpenAt B j r ↔ OpenAt U j (transform r X) := by
  obtain ⟨B,v⟩ := marginal_law X U
  refine ⟨B,v,fun _ _ _ t => v.strip_bound u (ll (ll (leP _ _) (leP _ _)) h) t,fun k => ?_⟩
  obtain ⟨E,e,w⟩ := v.ae (strip_interior u) k
  exact ⟨E,e,fun r a => w r a _ (transform_graph _ _)⟩

theorem joint (x : Interior X) (z : Interior Z) (h : Separated X Z ∨ Separated Z X)
    (U : Real M) :
    ∃ B : Real M, TwoLaw X Z U B ∧ (∃ n, 0 < absDet X Z n) ∧
      (∀ j p q n, BoundBy U j p q → 0 < absDet X Z n →
        BoundBy B j (scale (pow n) ⊠ scale (pow n) ⊠ p) (absDet X Z n ⊠ q)) ∧
      ∀ k, ∃ E : Real M, Bound E k ∧ ∀ r, ¬ OpenAt E k r →
        NonDyadic (transform r X) ∧ NonDyadic (transform r Z) ∧
        ∀ j, OpenAt B j r ↔ OpenAt U j (join (transform r X) (transform r Z)) := by
  obtain ⟨B,v⟩ := joint_law X Z U
  refine ⟨B,v,positive_depth x z h,fun _ _ _ _ t b => v.abs_density t b,fun k => ?_⟩
  obtain ⟨E,e,w⟩ := v.ae x z k
  exact ⟨E,e,fun r a => w r a _ _ (transform_graph _ _) (transform_graph _ _)⟩

/-- The output of this construction directly supplies the next family of
effectively closed levels. No effective access to their minima is assumed. -/
theorem minimum_pullback (v : TLe R O) (a : Computes (bit O) α) (u : Enumerates α U) :
    ∃ β : Fn M, ∃ W, Computes (bit O) β ∧ Enumerates β W ∧
      (∀ j X, ¬ OpenAt W j X ↔ ∃ Y, ¬ OpenAt U j Y ∧ Graph (evenTape R) (oddTape R) X Y) ∧
      ∀ j Y, MartinLof O Y → Least (fun Z => ¬ OpenAt U j Z) Y →
        ∃ X, transform R X = Y ∧ MartinLof O X ∧ NonDyadic X ∧
          Least (fun Z => ¬ OpenAt W j Z) X ∧
          (∀ Z, Graph (evenTape R) (oddTape R) Z Y → Z = X) ∧
          (∀ V, Graph (evenTape R) (oddTape R) X V → V = Y) ∧
          ∃ ℓ, triple (1 : N M) ≤ ℓ ∧ Strip ℓ X := by
  have b : TLe (join (evenTape R) (oddTape R)) O := by rw [recover_pair];exact v
  obtain ⟨β,W,c,d,e⟩ := effective_pullback ((join_l _ _).trans b) ((join_r _ _).trans b) a u
  refine ⟨β,W,c,d,e,fun j Y m h => ?_⟩
  obtain ⟨X,f,g,l,s,t,w,y⟩ := joined_minimum v m h
  exact ⟨X,f,g,l,⟨(e _ _).mpr s.1,fun Z p => s.2 Z ((e _ _).mp p)⟩,t,w,y⟩

end FirstJump.Scalar.Internal
