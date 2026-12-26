import IU862NativeRowsCompact

/-! Anchored finite tensor tests on the literal degree-array carrier.
The compact lift bank used here is the one in the printed proof. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 7000000
set_option maxRecDepth 7500

def FiniteWeightTower (M : Model.{u}) (Q W : M.obj) :=
  (∀ n : N M, Ultra M (Arrays M n.v) (read M Q n.v)) ∧
  (∀ n : N M, Ultra M (Deg M) (read M W n.v)) ∧
  (∀ n : N M, ExtendLaw M n (read M Q n.v) (read M W n.v) (read M Q (S n).v)) ∧
  ∀ i j : N M, i ≤ j → Pushes M (Arrays M j.v) (read M Q j.v)
    (Arrays M i.v) (read M Q i.v) (PrefixRestriction M i.v j.v)

/-- The analytic input to the finite law calculation is a genuinely
compact positive subset plus its exact local positive-extension laws.
It does not assert any marginal, countable zero-one or uniqueness. -/
def CompactTestProducer (M : Model.{u}) (laws W : M.obj) :=
  ∀ E, M.sub E (IU882.C M) → OuterCandidate M (ProductClopen M laws) E ≠ M.empty →
    ∃ (K : M.obj) (Pos : M.obj), M.sub K E ∧ M.mem K (ActualBorel M) ∧
      ModelOpen M (ClopenDiff M (IU882.C M) K) ∧
      M.mem M.empty (read M Pos (0 : N M).v) ∧
      PrefixWitnessesIn M Pos (RowsOfTapeEvent M K) ∧
      ∀ n : N M, RawLocalFull M Pos (read M W n.v) n

theorem full_raw_test {Q W Pos : M.obj} (ad : AD M) (tower : FiniteWeightTower M Q W)
    (localFull : ∀ n : N M, RawLocalFull M Pos (read M W n.v) n) (n : N M) :
    M.mem (RawTest M Pos n) (read M Q (S n).v) :=
  raw_full_test_of_local ad (tower.1 n) (tower.2.1 n) (tower.1 (S n)) (tower.2.2.1 n) (localFull n)

theorem tensor_full_passes_finite_tests {Q W Pos A : M.obj}
    (ad : AD M) (tower : FiniteWeightTower M Q W)
    (localFull : ∀ n : N M, RawLocalFull M Pos (read M W n.v) n)
    (n : N M) (asub : M.sub A (Arrays M n.v)) (a : M.mem A (read M Q n.v)) :
    ∃ p, M.mem p (Arrays M n.v) ∧ M.mem p A ∧
      ∀ j : N M, j < n → RawExtends M Pos j (Restrict M (S j).v p) := by
  let u := tower.1 n
  let P := fun (j : N M) (p : M.obj) => j < n ∧ ¬ M.mem (Restrict M (S j).v p) (RawTest M Pos j)
  have dp : EnumDef M P := fun j p =>
    (j.lt (Num.const n)).and (((vRestrict j.s.v p).mem (vRawTest Pos j)).neg)
  have h (j : N M) : Big M (read M Q n.v) (fun p => ¬ P j p) := by
    by_cases e : j < n
    · have push := tower.2.2.2 (S j) n (Sle.mpr e)
      have sub := fun z t => ((raw_test_spec Pos j z).mp t).1
      have ae := (push _ sub).mp (full_raw_test ad tower localFull j)
      have g := prefixRestriction_map (M:=M) (nat_sub_of_le (Sle.mpr e))
      have ae' := (push_inv_big u g.1).mp ae
      exact u.mono ae' (fun p h b z => z.2 (by rwa [← g.2 _ h]))
    · exact u.all (fun _ _ b => e b.1)
  have z := countable_union_avoid u (no_free_omega_of_ad ad) dp h
  have b := u.combine ((u.big_iff asub).mpr a) z (fun _ _ l r => And.intro l r)
  obtain ⟨p,pp,d⟩ := u.witness b
  exact ⟨p,pp,d.1,fun j e => ((raw_test_spec Pos j _).mp
    (Classical.byContradiction (fun h => d.2 j ⟨e,h⟩))).2⟩

variable {Γ : Type u} {C : Ctx M Γ}

def TapePrefixEvent (M : Model.{u}) (n : N M) (A : M.obj) :=
  collect M (fun x => M.mem x (IU882.C M) ∧ M.mem (Restrict M n.v (TapeDegrees M (view M x))) A)

theorem tapePrefixEvent_spec (n : N M) (A x : M.obj) :
    M.mem x (TapePrefixEvent M n A) ↔
      M.mem x (IU882.C M) ∧ M.mem (Restrict M n.v (TapeDegrees M (view M x))) A :=
  collect_spec _ (sep _ ((vRestrict (Num.const n).v (vTapeDegrees (RV.view (V.root M)))).mem (V.const A))) _

theorem vTapePrefixEvent {n : Γ → N M} {A : Γ → M.obj} (dn : Num C n) (dA : V C A) :
    V C (fun t => TapePrefixEvent M (n t) (A t)) := by
  apply V.spec (r:=fun t B => ∀ x, M.mem x B ↔
    M.mem x (IU882.C M) ∧ M.mem (Restrict M (n t).v (TapeDegrees M (view M x))) (A t))
  · apply D.all
    let x := V.last C.up
    exact (x.mem (V.last C).up).iff ((x.mem (V.const _)).and
      ((vRestrict dn.up.up.v (vTapeDegrees (RV.view x))).mem dA.up.up))
  · exact fun t B => ⟨fun h => M.ext _ _ fun x => (h x).trans (tapePrefixEvent_spec _ _ x).symm,
      by rintro rfl; exact tapePrefixEvent_spec _ _⟩

theorem tapePrefixEvent_sub (n : N M) (A : M.obj) :
    M.sub (TapePrefixEvent M n A) (IU882.C M) :=
  fun x h => ((tapePrefixEvent_spec n A x).mp h).1

theorem tapePrefixEvent_pull (n : N M) (A : M.obj) :
    DegreePullback M (inv M (Arrays M M.omega) (PrefixRestriction M n.v M.omega) A) =
      TapePrefixEvent M n A := by
  apply M.ext
  intro x
  rw [degreePullback_spec,tapePrefixEvent_spec,inv_spec]
  have d := tapeDegrees_arrays (view M x)
  rw [and_iff_right d,(prefixRestriction_map (nat_sub_omega n)).2 _ d]

theorem tensor_full_raw_complement_null {Q W laws A : M.obj}
    (ad : AD M) (tower : FiniteWeightTower M Q W)
    (analytic : CompactTestProducer M laws W)
    (n : N M) (asub : M.sub A (Arrays M n.v)) (a : M.mem A (read M Q n.v)) :
    OuterCandidate M (ProductClopen M laws) (ClopenDiff M (IU882.C M) (TapePrefixEvent M n A)) = M.empty := by
  apply Classical.byContradiction
  intro non
  obtain ⟨K,Pos,sub,_,_,base0,witness,localFull⟩ := analytic _
    (tapeDiff_sub (fun _ e => e)) non
  obtain ⟨p,pp,pA,steps⟩ := tensor_full_passes_finite_tests ad tower localFull n asub a
  obtain ⟨t,tK,tr,rep⟩ := raw_finite_witness ad n pp base0 witness steps
  have no : ¬ M.mem p A := rowsOfTapeEvent_prefix_projects
    (fun x m e => ((clopenDiff_spec _ _ _).mp (sub _ m)).2
      ((tapePrefixEvent_spec n A _).mpr ⟨(C_spec _).mpr ⟨_,rfl⟩,by rwa [view_eq]⟩)) pp rep tr tK
  exact no pA

end IU862.Native.Arithmetic
end
