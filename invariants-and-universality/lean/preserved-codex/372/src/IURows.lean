import IUCategory
import IULevel
import IUCountable

open Set Function Filter Topology
namespace InvariantsUniversality.ShaniFilter
noncomputable section

/-- Even bits read a penultimate row, odd bits read a final column. -/
def rows : Mat ≃ₜ Mat × Mat where
  toFun b := (fun i k => b i (2*k), fun j i => b i (2*j+1))
  invFun z i k := if k % 2 = 0 then z.1 i (k/2) else z.2 (k/2) i
  left_inv b := by
    funext i k
    change (if k % 2 = 0 then b i (2*(k/2)) else b i (2*(k/2)+1)) = b i k
    split <;> congr 1 <;> omega
  right_inv z := by
    apply Prod.ext
    · funext i k
      change (if (2*k) % 2 = 0 then z.1 i (2*k/2) else z.2 (2*k/2) i) = z.1 i k
      rw [ite_eq_left (by omega), show 2*k/2 = k by omega]
    · funext j i
      change (if (2*j+1) % 2 = 0 then z.1 i ((2*j+1)/2) else z.2 ((2*j+1)/2) i) = z.2 j i
      rw [ite_eq_right (by omega), show (2*j+1)/2 = j by omega]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine continuous_pi fun i => continuous_pi fun k => ?_
    by_cases h : k % 2 = 0 <;> simp [h] <;> fun_prop

variable {n : ℕ} {p q : P n} {b c : Mat}

def Tower (p : P n) (b : Mat) := Valid n p (rows b).1 ∧ Legal (rows b).1 (rows b).2

def readX (p : P n) (b : Mat) (v : Tower p b) : X n := ⟨(p,rows b),v⟩

theorem tower_meas : MeasurableSet {z : P n × Mat | Tower z.1 z.2} := by
  have m : Measurable fun z : P n × Mat => rows z.2 := rows.continuous.measurable.comp measurable_snd
  exact ((valid_borel measurable_fst m.fst).and (legal_borel m.fst m.snd)).setOf

theorem tower_gen : ∀ᵇ z : P n × Mat, Tower z.1 z.2 :=
  (pull ((Homeomorph.refl (P n)).prodCongr rows)).eventually generic_X

private lemma permValid (σ : Equiv.Perm ℕ) (v : Valid n p b) : Valid n p (b ∘ σ) := by
  cases n with
  | zero => trivial
  | succ n =>
    rw [Valid] at v ⊢
    refine ⟨v.1,fun j => v.2.1 (σ j),?_,fun i k e j => v.2.2.2 i k e (σ j)⟩
    intro i
    obtain ⟨j,hj⟩ := v.2.2.1 i
    exact ⟨σ.symm j,by simpa using hj⟩

private lemma permTowerOne (σ : Equiv.Perm ℕ) (v : Tower p b) : Tower p (b ∘ σ) := by
  refine ⟨permValid σ v.1,?_,fun i => v.2.2.1 (σ i),fun i k e j => v.2.2.2 (σ i) (σ k) e j⟩
  intro j
  obtain ⟨i,hi⟩ := v.2.1 j
  exact ⟨σ.symm i,by change (rows b).2 j (σ (σ.symm i)) = true; simpa⟩

theorem permTower (σ : Equiv.Perm ℕ) : Tower p (b ∘ σ) ↔ Tower p b := by
  refine ⟨fun h => ?_, permTowerOne σ⟩
  simpa [Function.comp_def] using permTowerOne σ.symm h

private theorem reindexS {V : Type} (u : ℕ → V) (M : Mat) (σ : Equiv.Perm ℕ) :
    S u M = S (u ∘ σ) (fun j => M j ∘ σ) := by
  funext j
  ext v
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨σ.symm i,by simpa using hi,by simp⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨σ i,hi,rfl⟩

theorem permS (σ : Equiv.Perm ℕ) (v : Tower p b) (w : Tower p (b ∘ σ)) :
    S (d (readX p b v)) (lastM (readX p b v)) =
      S (d (readX p (b ∘ σ) w)) (lastM (readX p (b ∘ σ) w)) := by
  change S (lower n p (rows b).1) (rows b).2 =
    S (lower n p ((rows b).1 ∘ σ)) (fun j => (rows b).2 j ∘ σ)
  rw [restrict_lower]
  exact reindexS _ _ σ

theorem permE (σ : Equiv.Perm ℕ) (v : Tower p b) (w : Tower p (b ∘ σ)) :
    E (readX p b v) (readX p (b ∘ σ) w) :=
  extends_Sh (congrArg range (permS σ v w))

/-- Swapping the specified rows of two independent sequences is an involution. -/
def exchangeRows (A : Rows) : Mat × Mat ≃ₜ Mat × Mat :=
  let swap : Mat × Mat → Mat × Mat := fun z =>
    (resampleRows A z.1 z.2, resampleRows A z.2 z.1)
  have inv : Involutive swap := by
    intro z
    apply Prod.ext <;> funext i <;> by_cases h : i ∈ A <;> simp [swap,resampleRows,h]
  have cont : Continuous swap := by
    apply Continuous.prodMk <;> refine continuous_pi fun i => ?_ <;>
      by_cases h : i ∈ A <;> simp [resampleRows,h] <;> fun_prop
  ⟨⟨swap,swap,inv,inv⟩,cont,cont⟩

theorem replacement (A : Rows) (v : Tower p b) (w : Tower p (resampleRows A b c)) :
    let x := readX p b v
    let y := readX p (resampleRows A b c) w
    (∃ J, Hits (lastM x) A J ∧ Hits (lastM y) A J ∧
      ∀ K, J ⊆ K → B (d x) (lastM x) K = B (d y) (lastM y) K) ∧ E x y := by
  apply replace_rows v.1 w.1 v.2 w.2 A
  intro i hi
  have hs : resampleRows A b c i = b i := ite_eq_right hi
  exact ⟨funext fun k => congrFun hs.symm (2*k),fun j => congrFun hs.symm (2*j+1)⟩

theorem replaceGen (h : ∀ᵇ b, Tower p b) (A : Rows) :
    ∀ᵇ z : Mat × Mat, ∃ (v : Tower p z.1) (w : Tower p (resampleRows A z.1 z.2)),
      E (readX p z.1 v) (readX p (resampleRows A z.1 z.2) w) := by
  have left : ∀ᵇ z : Mat × Mat, Tower p z.1 :=
    (tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst).eventually h
  filter_upwards [left,(pull (exchangeRows A)).eventually left] with z v w
  exact ⟨v,w,(replacement (c := z.2) A v w).2⟩

/-- Only permute the bits of the first tape. The full last matrix stays fixed. -/
def shiftRows (σ : Equiv.Perm ℕ) : Mat ≃ₜ Mat :=
  let t : Mat ≃ₜ Mat := Homeomorph.piCongrRight fun _ : ℕ =>
    (Homeomorph.piCongrLeft (Y := fun _ => Bool) σ).symm
  rows.trans ((t.prodCongr (.refl _)).trans rows.symm)

theorem shiftRows_spec (σ : Equiv.Perm ℕ) (b : Mat) :
    rows (shiftRows σ b) = (fun i => (rows b).1 i ∘ σ, (rows b).2) :=
  rows.apply_symm_apply _

theorem alignLower (hp : Distinct n p) (hq : Distinct n q) (e : Rel n p q) :
    ∃ σ : Equiv.Perm ℕ, ∀ b : Mat,
      lower n p (rows b).1 = lower n q (rows (shiftRows σ b)).1 := by
  cases n with
  | zero =>
    refine ⟨Equiv.refl _,fun b => ?_⟩
    rw [shiftRows_spec]
    rfl
  | succ n =>
    let u := lower n (fun i => p i.castSucc) (p (Fin.last n))
    let v := lower n (fun i => q i.castSucc) (q (Fin.last n))
    change Injective u at hp
    change Injective v at hq
    change range u = range v at e
    obtain ⟨f,hf⟩ := Classical.axiomOfChoice (show ∀ i, ∃ j, u j = v i from
      fun i => e.symm.subset (mem_range_self i))
    have hf' : Bijective f := by
      constructor
      · exact fun i j h => hq ((hf i).symm.trans ((congrArg u h).trans (hf j)))
      · intro j
        obtain ⟨i,hi⟩ := e.subset (mem_range_self j)
        exact ⟨i,hp ((hf i).trans hi)⟩
    let σ := Equiv.ofBijective f hf'
    refine ⟨σ,fun b => ?_⟩
    rw [shiftRows_spec]
    change S u (rows b).1 = S v (fun i => (rows b).1 i ∘ σ)
    rw [reindexS u (rows b).1 σ, show u ∘ σ = v from funext hf]

theorem alignRows (hp : Distinct n p) (hq : Distinct n q) (e : Rel n p q) :
    ∃ t : Mat ≃ₜ Mat, ∀ (b : Mat) (v : Tower p b) (w : Tower q (t b)),
      E (readX p b v) (readX q (t b) w) := by
  obtain ⟨σ,hs⟩ := alignLower hp hq e
  refine ⟨shiftRows σ,fun b _ _ => ?_⟩
  exact congrArg₂ F (hs b) (congrArg Prod.snd (shiftRows_spec σ b)).symm

end
end InvariantsUniversality.ShaniFilter
