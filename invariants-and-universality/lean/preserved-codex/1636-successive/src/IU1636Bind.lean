import IU1636Reading
import IU1635Complete

/-! The same signed graph, mixed table, records and final test.
No intermediate specialization to the two-valued algebra. -/
noncomputable section
namespace IU.Model1636.Steps
open Cardinal EastonGround IU1631 IU1632 IU1633 EastonBV EastonBV.Name
open IU.Root.Ch17.JointGroups
variable {P : Type} [Preorder P] {F : Table P} {e : Roster}
local notation "B" => PosetRO P
local notation "D" => PosetRO (Pair F e)

def Wins (F : Table P) : Prop :=
  ∀ t : Square → Index B Labels, ∃ f : Fin 2 → Labels → Index B Labels,
    ∀ x : Square, ∀ i j a, (f 0 (x 0)).piece i ⊓ (f 1 (x 1)).piece j ⊓ (t x).piece a ≤
      (F (fun k => if k = 0 then i else j)).piece a

theorem of_square (h : ColorSquare P Labels Labels) : ∃ F : Table P, Wins F := by
  obtain ⟨H,hH⟩ := h
  let duo (x y : Labels) (i : Fin 2) := if i = 0 then x else y
  have eta (x : Square) : duo (x 0) (x 1) = x := by funext i; fin_cases i <;> rfl
  refine ⟨fun x => H (x 0) (x 1),fun t => ?_⟩
  obtain ⟨f,g,hfg⟩ := hH (fun i j => t (duo i j))
  refine ⟨fun k => if k = 0 then f else g,fun x i j a => ?_⟩
  have hh := hfg (x 0) (x 1) i j a
  rw [eta] at hh
  exact hh

def input (F : Table P) (e : Roster) (a : Index B Labels) : RealName (PosetRO (Pair F e)) :=
  realOfColor (Pair.real F e) (raised F e a)

theorem cut_eq {A : Type} [CompleteBooleanAlgebra A] {p q x y : A}
    (h : p ⊓ x = p ⊓ y) (hl : q ≤ p) : q ⊓ x = q ⊓ y :=
  (ShelahActual.equivBool_context ..).mp (hl.trans ((ShelahActual.equivBool_context ..).mpr h))

theorem hit (hw : Wins F) (e : Roster) (n : ℕ) (t : Square → Index B Labels) :
    ∃ f : Fin 2 → Labels → RealName (PosetRO (Pair F e)), ∀ x : Square,
      mix (t x) (Pair.value F e n) = Pair.test F e n (fun k => f k (x k)) := by
  obtain ⟨f,hf⟩ := hw t
  refine ⟨fun k y => input F e (f k y),fun x => ?_⟩
  let X (k : Fin 2) := input F e (f k (x k))
  let v := Pair.value F e n
  have loc (p : PosetRO (Pair F e)) (i j a : Labels)
      (h₀ : p ≤ pull F e ((f 0 (x 0)).piece i)) (h₁ : p ≤ pull F e ((f 1 (x 1)).piece j))
      (ha : p ≤ pull F e ((t x).piece a)) :
      p ⊓ mix (t x) v = p ⊓ Pair.test F e n X := by
    let z (k : Fin 2) := if k = 0 then i else j
    have h : p ≤ pull F e ((F z).piece a) := by
      apply le_trans _ (pull_order.mpr (hf x i j a))
      rw [pull_inf,pull_inf]
      exact le_inf (le_inf h₀ h₁) ha
    have hX (k : Fin 2) : Agree p (X k) (Pair.real F e (z k)) := by
      apply realOfColor_at _ (raised F e (f k (x k))) (z k)
      fin_cases k
      · exact h₀
      · exact h₁
    rw [mix_at _ _ a ha, fsigma_ext (Pair.test_fsigma F e n) _ _ _ hX, Pair.trace,
      mix_at _ _ a h]
  refine by_cases_index (raised F e (f 0 (x 0))) fun i =>
    by_cases_index (raised F e (f 1 (x 1))) fun j =>
    by_cases_index (raised F e (t x)) fun a => ?_
  simp only [← inf_assoc]
  exact loc _ i j a inf_le_right (inf_le_left.trans inf_le_right) (inf_le_left.trans inf_le_left)

theorem universal (hw : Wins F) (hc : SparseSpectrum.ClosedBelow nu P)
    (he : Function.Surjective e) :
    IU1633.Universal (X := fun _ => Labels) axis (combined (Pair.test F e)) := by
  intro a
  choose d hd using fun x => nice hc he (a x)
  choose f hf using fun n k => hit hw e n (fun x => d x n k)
  let g := fun i y => bundle (fun j => f j.unpair.1 j.unpair.2 i y)
  refine ⟨g,fun x => (hd x).trans (iSup_congr fun n => iSup_congr fun k => ?_)⟩
  simp only [g,row_bundle,Nat.unpair_pair]
  exact hf n k x

open IU1633.Names
def NamedDecoder {A : Type} [CompleteBooleanAlgebra A] (W : Name A) : Prop :=
  sub W (space A (Fin 2)) = ⊤ ∧ NamedFSigma (Fin 2) W ∧
    universalTruth (X := fun _ => Labels) axis W = ⊤ ∧ NamedBits W ∧ RealTargets W

theorem realization (hw : Wins F) (hc : SparseSpectrum.ClosedBelow nu P)
    (he : Function.Surjective e) : ∃ W : Name D, NamedDecoder W := by
  have hfs := combined_fsigma (Pair.test_fsigma F e)
  obtain ⟨W,hsub,hW⟩ := (test_iff _).mp (fsigma_ext hfs)
  have hwf := (fsigma_iff (Fin 2) W).mp (hW.symm ▸ hfs)
  have hu : IU1633.Universal (X := fun _ => Labels) axis (test W) := by
    rw [hW]
    exact universal hw hc he
  exact ⟨W,hsub,hwf,(truth_iff _ _).mp hu,named_bits hwf,readRows_universal hu⟩

abbrev GroundGCH := ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → (2 : Cardinal) ^ κ = Order.succ κ

theorem locked (gch : GroundGCH) :
    ∃ (g : IU1635.Gates theta nu) (L : IntervalLadderSystem lam nu),
      Nonempty g.Full ∧ g.Signed ∧ g.Size ∧ g.Closed ∧ g.CC ∧
      IU1635.Universal g.Full (Order.succ nu) g.host ∧ Intermediate (PosetRO g.Full) L :=
  receive_locked gch (fun {Λ θ ν} => IU1635.uni_locked_block_complete Λ θ ν)

theorem table (gch : GroundGCH) {g : IU1635.Gates theta nu} (hc : g.Closed) (hcc : g.CC)
    (hu : IU1635.Universal g.Full (Order.succ nu) g.host) : ∃ F : Table g.Full, Wins F := by
  apply of_square
  have hν : ℵ₀ ≤ nu := aleph0_le_aleph _
  have bits : BitSquare g.Full (DeltaCount.Stage (Order.succ nu)) :=
    ⟨g.host.bit,graph_to_named_table (hν.trans (Order.le_succ _)) hu⟩
  have few := countable_palette (ground_continuum gch) (full_closed isRegular_aleph_one hc) bits
  have all := successor_color_square hν (full_protects_gch isRegular_aleph_one gch hcc) few
  exact Eq.mp (congrArg (fun k => ColorSquare g.Full (DeltaCount.Stage k) (DeltaCount.Stage k)) succ_nu) all
end IU.Model1636.Steps
