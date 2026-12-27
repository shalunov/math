import IU13BFinite
import IU13BPayoff
import IU13BCandidate

/-! §13.B.1, local output. The three fixed, purely numerical tables
are exposed, as are the exact fragments of the supplied ground.
Neither a triple carrier, an order on triples nor a numbering is input. -/
noncomputable section
namespace IU13B.Tables
open IUActualGroundForcing IU13B.First.Ground IU13B.Internal ZFSet
open InvariantsUniversality.BT13B InvariantsUniversality.BorelWadge

variable {M : Z}

theorem construct
    (down : ∀ {x y : Z}, y ∈ M → x ∈ y → x ∈ M)
    (B : ModelsGround M) (U : SequenceFragment M) (L : Enumerated M endpoints)
    (C₁ : ModelsPoset M) (C₂ : ModelsSeparation M) (V : ModelsRead M) (H : ModelsCuts M)
    (fin : Syntax.finiteSep.Realize M []) (sep : Syntax.collect.Realize M [])
    (cmp : Syntax.compare.Realize M []) (rel : relationSep.Realize M [])
    (hn : lengths ∈ M) (hr : prefixes ∈ M) (ht : grid ∈ M) :
    ∃ (P : InternalForcing M) (A : Assigned P)
      (hc : carrier number (stock A B U V) ∈ M) (ho : order number (stock A B U V) ∈ M),
    let Q := poset number P hc ho
    (∃ e : P.Conditions, e.val = endpoints ∧ ∀ p : P.Conditions, P.le p e) ∧
    (∀ u : ℕ → P.Conditions, seqCode (fun n => (u n).val) ∈ M →
      (∀ n, P.le (u (n+1)) (u n)) →
      ∃ q : P.Conditions, q.val = sUnion (range fun n => (u n).val) ∧ ∀ n, P.le q (u n)) ∧
    (∀ G : Set P.Conditions, Generic P G → ∀ x : Z, x ⊆ omegaSet →
      (x ∈ extension P G ↔ x ∈ M)) ∧
    (∀ G : Set Q.Conditions, Generic Q G →
      Generic P (project P (liftFilter G)) ∧
      ∀ (e : List ℕ ≃ ℕ) (D : Set Square), Rank.Traces D →
        ∀ f : C → Square, Continuous f → Rank.table e f ∈ M →
        cantorWF e ≠ f ⁻¹' D ∧ cantorWF e ≠ f ⁻¹' Dᶜ) ∧
    (Countable ↥M →
      (∀ p : Q.Conditions, ∃ G, Generic Q G ∧ p ∈ G) ∧
      ∃ (test : Q.Conditions → Set C) (read : Z → C → C),
        (∀ p, MeasurableSet (test p)) ∧ (∀ τ, Measurable (read τ)) ∧
        ∀ G, ∀ hg : Generic Q G,
          let w := streamEquiv (generic_meets B H U.omega_mem hg).stream
          (∀ p, w ∈ test p ↔ p ∈ G) ∧
          ∀ τ ∈ M, ∀ n, read τ w n = true ↔ digit n ∈ val Q G τ) := by
  obtain ⟨P,A,top,closed,preserve⟩ := assignment_order_preserves down B U L C₁ C₂
  obtain ⟨hc,ho⟩ := internal_sets A B U V (finite_powers P B U fin) hn hr ht sep cmp
  refine ⟨P,A,hc,ho,top,closed,preserve,?_,?_⟩
  · intro G hg
    let s : Rank.Stage := ⟨M,P,A,B,H,U,V,rel,number,hc,ho,G,hg⟩
    exact ⟨project_generic H hg,fun e _ d _ h m => Rank.both e d h s m⟩
  · intro count
    exact ⟨fun p => generic_through p,stage_reading (P := P) hc ho B H U.omega_mem⟩

end IU13B.Tables
