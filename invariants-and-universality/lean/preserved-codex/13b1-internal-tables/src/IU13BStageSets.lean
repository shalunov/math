import IU13BAbsolute

/-! The two consumer memberships, their exact nominal one-step
consequences and the countable-ground name reader. -/
noncomputable section
namespace IU13B.Arith
open IUActualGroundForcing IU13B.First.Ground ZFSet
variable {s : Ground} {X : Type 1} {Γ : Env s X}

open IU13B.Internal IU13B.Tables InvariantsUniversality.BT13B
open InvariantsUniversality.BorelWadge

variable {M : Z}

theorem sets {P : InternalForcing M} (A : Assigned P) (B : ModelsGround M)
    (U : SequenceFragment M) (V : ModelsRead M)
    (sep : Separates M) (rep : Replaces M)
    (fin : Tables.Syntax.finiteSep.Realize M []) (collect : Tables.Syntax.collect.Realize M [])
    (cmp : Tables.Syntax.compare.Realize M []) :
    carrier number (stock A B U V) ∈ M ∧ order number (stock A B U V) ∈ M := by
  obtain ⟨h,k,l⟩ := all_tables ⟨M,P,B,U⟩ sep rep
  exact internal_sets A B U V (finite_powers P B U fin) h k l collect cmp

theorem stage
    (down : ∀ {x y : Z}, y ∈ M → x ∈ y → x ∈ M)
    (B : ModelsGround M) (U : SequenceFragment M) (L : Enumerated M endpoints)
    (C₁ : ModelsPoset M) (C₂ : ModelsSeparation M) (V : ModelsRead M) (H : ModelsCuts M)
    (sep : Separates M) (rep : Replaces M)
    (fin : Tables.Syntax.finiteSep.Realize M []) (collect : Tables.Syntax.collect.Realize M [])
    (cmp : Tables.Syntax.compare.Realize M []) (rel : relationSep.Realize M []) :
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
      Readback Q G lengths ∧ Readback Q G prefixes ∧ Readback Q G grid ∧
      (∀ p q : R, code number p ∈ extension Q G → code number q ∈ extension Q G →
        (Extends (extension Q G) prefixes grid (code number p) (code number q) ↔ p.Ext q)) ∧
      (∀ (e : List ℕ ≃ ℕ) (D : Set Square), Rank.Traces D →
        ∀ f : C → Square, Continuous f → Rank.table e f ∈ M →
        cantorWF e ≠ f ⁻¹' D ∧ cantorWF e ≠ f ⁻¹' Dᶜ) ∧
      ∃ w : C, let r := streamEquiv.symm w
             (∀ p : R, ∀ hp : p ∈ (stock A B U V).pool, ∀ c : C, p.Codes (codeEquiv.symm c) →
                ((⟨code number p,in_carrier number hp⟩ : Q.Conditions) ∈ G ↔
                  Reads (codeEquiv.symm c) r)) ∧
             (∀ x y, pair (tape x) (tape y) ∈ sUnion (filterSet P (project P (liftFilter G))) ↔
                tape x ∈ M ∧ g r x = y) ∧
             (∀ x, E x → g r x = fun _ => false) ∧
             (∀ x, tape x ∈ M → tape (g r x) ∈ M ∧ ∃ j, x ∈ K r j ∧ h r j x = g r x) ∧
             (∀ D : Set (C × C),
                (∀ v : C → C, Continuous v → MeasurableSet {x | (x, v x) ∈ D}) →
                ∃ T : Set C, MeasurableSet T ∧ ∀ x, tape x ∈ M → (x ∈ T ↔ (x,g r x) ∈ D)) ∧
             (∀ D : Set (ℝ × ℝ),
                (∀ v : ℝ → ℝ, Continuous v → MeasurableSet {x | (x, v x) ∈ D}) →
                ∀ n, ∃ T : Set C, MeasurableSet T ∧ ∀ x, tape x ∈ M →
                  (x ∈ T ↔ (x,g r x) ∈ Line.realPull D n))) ∧
    (Countable ↥M →
      (∀ p : Q.Conditions, ∃ G, Generic Q G ∧ p ∈ G) ∧
      ∃ (test : Q.Conditions → Set C) (read : Z → C → C),
        (∀ p, MeasurableSet (test p)) ∧ (∀ τ, Measurable (read τ)) ∧
        ∀ G, ∀ hg : Generic Q G,
          let w := streamEquiv (generic_meets B H U.omega_mem hg).stream
          (∀ p, w ∈ test p ↔ p ∈ G) ∧
          ∀ τ ∈ M, ∀ n, read τ w n = true ↔ digit n ∈ val Q G τ) := by
  obtain ⟨P,A,top,closed,preserve⟩ := assignment_order_preserves down B U L C₁ C₂
  obtain ⟨hc,ho⟩ := sets A B U V sep rep fin collect cmp
  let Q := poset number P hc ho
  refine ⟨P,A,hc,ho,top,closed,preserve,?_,?_⟩
  · intro G hg
    let st : Rank.Stage := ⟨M,P,A,B,H,U,V,rel,number,hc,ho,G,hg⟩
    obtain ⟨h,_,w⟩ := one_step H C₂ hg
    obtain ⟨_,a,b,c,_,_,_,_,k,_⟩ := absolute Q U B sep rep hg
    rw [val_checkName Q G hg.nonempty,val_checkName Q G hg.nonempty] at k
    exact ⟨h,a,b,c,k,fun e _ d _ f m => Rank.both e d f st m,w⟩
  · intro count
    exact ⟨fun p => generic_through p,stage_reading (P := P) hc ho B H U.omega_mem⟩

end IU13B.Arith
