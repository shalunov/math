import IU1636Narrow

/-! Nice names over a countably closed base. The countable array
of record codes is an old name, never a ground witness chosen globally. -/
noncomputable section
namespace IU.Model1636.Steps
open Cardinal EastonGround IU1631 IU1632 IU1633
open Pair (value)
variable {P : Type} [Preorder P] {F : Table P} {e : Roster}
local notation "B" => PosetRO P
local notation "D" => PosetRO (Pair F e)

abbrev Code := ℕ → ℕ → Labels
def read (F : Table P) (e : Roster) (d : Code) := ⨆ n, ⨆ k, value F e n (d n k)

theorem local_read (hc : SparseSpectrum.ClosedBelow nu P) (he : Function.Surjective e)
    (b : D) (p : P) :
    ∃ q ≤ p, ∃ d, pull F e (condition q) ⊓ b = pull F e (condition q) ⊓ read F e d := by
  classical
  obtain ⟨q,hq,s,hs,hgood,hcov⟩ := narrow hc p b (fun r => condition r ≤ b)
    (fun r hr => ⟨r,le_rfl,hr⟩)
  obtain ⟨slot,hinj⟩ := Set.countable_iff_exists_injective.mp hs
  let A := pull F e (condition q)
  choose stage code rep using Pair.represented (F := F) he
  have local_rep (r : s) : A ⊓ value F e (stage r) (code r) = A ⊓ condition r.val := by
    rw [← rep r.val,← inf_assoc, inf_eq_left.mpr
      (show A ≤ pull F e (condition r.val.base) from
        pull_order.mpr (condition_mono (hgood r r.property).1))]
  have cell (n k : ℕ) : ∃ a, A ⊓ value F e n a ≤ b ∧
      ∀ r : s, stage r = n → slot r = k → A ⊓ condition r.val ≤ value F e n a := by
    by_cases h : ∃ r : s, stage r = n ∧ slot r = k
    · obtain ⟨r,rfl,rfl⟩ := h
      refine ⟨code r, (local_rep r).le.trans (inf_le_right.trans (hgood r r.property).2),?_⟩
      intro t _ ht
      rw [hinj ht,← local_rep]
      exact inf_le_right
    obtain ⟨a,ha⟩ := Pair.padded F he n
    exact ⟨a,by rw [ha,inf_bot_eq]; exact bot_le, fun r hr hk => (h ⟨r,hr,hk⟩).elim⟩
  choose d hd hw using cell
  refine ⟨q,hq,d,le_antisymm (le_inf inf_le_left ?_) (le_inf inf_le_left ?_)⟩
  · refine (le_inf (show A ⊓ b ≤ A from inf_le_left) hcov).trans ?_
    rw [inf_iSup_eq]
    exact iSup_le fun r => le_iSup_of_le (stage r) (le_iSup_of_le (slot r) (hw _ _ r rfl rfl))
  · simp only [read,inf_iSup_eq]
    exact iSup_le fun n => iSup_le (hd n)

theorem choose_old {X : Type} [Nonempty X] (b : D) (f : X → D)
    (h : ∀ p : P, ∃ q ≤ p, ∃ x, pull F e (condition q) ⊓ b = pull F e (condition q) ⊓ f x) :
    ∃ a : Index B X, ∀ x, pull F e (a.piece x) ⊓ b = pull F e (a.piece x) ⊓ f x := by
  let U (x : X) (p : P) := pull F e (condition p) ⊓ b = pull F e (condition p) ⊓ f x
  have ht : ⊤ ≤ ⨆ x, event (U x) := by
    refine dense_le fun p _ => ?_
    obtain ⟨q,hq,x,hx⟩ := h p
    exact ⟨q,hq,le_iSup_of_le x (event_intro hx)⟩
  obtain ⟨a,ha⟩ := Index.select _ ht
  refine ⟨a,fun x => ?_⟩
  have he : pull F e (event (U x)) ⊓ b = pull F e (event (U x)) ⊓ f x := by
    rw [event,pull_iSup,iSup_inf_eq,iSup_inf_eq]
    exact iSup_congr fun p => p.property
  have hl : pull F e (a.piece x) ≤ pull F e (event (U x)) :=
    pull_order.mpr ((top_inf_eq _).ge.trans (ha x))
  exact (ShelahActual.equivBool_context ..).mp
    (hl.trans ((ShelahActual.equivBool_context ..).mpr he))

theorem read_old (hc : SparseSpectrum.ClosedBelow nu P) (he : Function.Surjective e) (b : D) :
    ∃ a : Index B Code, ∀ d, pull F e (a.piece d) ⊓ b = pull F e (a.piece d) ⊓ read F e d := by
  let : Nonempty Labels := ⟨zeroColor uncountable_lam.le⟩
  exact choose_old b (read F e) (local_read hc he b)

def constant {X : Type} (x : X) : Index B X := by
  classical
  exact ⟨fun y => if x = y then ⊤ else ⊥,top_unique (le_iSup_of_le x (by simp)),
    by
      intro i j h
      by_cases hx : x = i
      · simp [hx, h]
      · simp [hx]⟩

def coord (a : Index B Code) (n k : ℕ) := a.mix fun d => constant (d n k)

theorem coord_at (a : Index B Code) (n k : ℕ) (d : Code) :
    a.piece d ≤ (coord a n k).piece (d n k) :=
  le_iSup_of_le d (by simp [constant])

theorem by_cases_index {A X : Type} [CompleteBooleanAlgebra A] (i : Index A X) {u v : A}
    (h : ∀ x, i.piece x ⊓ u = i.piece x ⊓ v) : u = v := by
  have he := iSup_congr h
  rwa [← iSup_inf_eq,← iSup_inf_eq,i.total,top_inf_eq,top_inf_eq] at he

theorem nice (hc : SparseSpectrum.ClosedBelow nu P) (he : Function.Surjective e) (b : D) :
    ∃ d : ℕ → ℕ → Index B Labels, b = ⨆ n, ⨆ k, mix (d n k) (value F e n) := by
  obtain ⟨a,ha⟩ := read_old hc he b
  refine ⟨coord a,by_cases_index (raised F e a) fun d => (ha d).trans ?_⟩
  simp only [read,inf_iSup_eq]
  exact iSup_congr fun n => iSup_congr fun k =>
    (mix_at _ _ (d n k) (pull_order.mpr (coord_at a n k d))).symm
end IU.Model1636.Steps
