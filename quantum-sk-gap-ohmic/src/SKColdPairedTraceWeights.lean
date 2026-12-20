module
public import SKColdCurrentJointProduct
public import SKColdCurrentColorCount

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped BigOperators ENNReal Classical
namespace SKCold.Current

variable {T L R : Type}

/-- One transcript queries a distinct left and right original edge at every
slot. Slots can include closed (zero-count) tests. -/
structure PairedTrace (T L R : Type) where
  left : T ↪ L
  right : T ↪ R
  cap : T → ℕ
  leftRest : L → ℕ
  rightRest : R → ℕ

/-- Replace only the queried label values, preserving all unqueried edges. -/
def slotOverlay {U : Type} (f : T ↪ U) (a : T → ℕ) (rest : U → ℕ) (e : U) : ℕ :=
  if h : ∃ t, f t=e then a h.choose else rest e

theorem slotOverlay_at {U : Type} (f : T ↪ U) (a : T → ℕ) (rest : U → ℕ) (t : T) :
    slotOverlay f a rest (f t)=a t := by
  unfold slotOverlay
  have h : ∃ t', f t'=f t := ⟨t,rfl⟩
  rw [dif_pos h, f.injective h.choose_spec]

theorem slotOverlay_off {U : Type} (f : T ↪ U) (a : T → ℕ) (rest : U → ℕ)
    (e : U) (h : e ∉ Set.range f) : slotOverlay f a rest e=rest e := dif_neg h

def PairedTrace.build (D : PairedTrace T L R) (u : UpCount D.cap) :
    (L → ℕ) × (R → ℕ) :=
  (slotOverlay D.left (fun t => (u t : ℕ)) D.leftRest,
    slotOverlay D.right (fun t => D.cap t-(u t : ℕ)) D.rightRest)

def PairedTrace.matches (D : PairedTrace T L R) (p : (L → ℕ) × (R → ℕ)) : Prop :=
  (∀ t, p.1 (D.left t)+p.2 (D.right t)=D.cap t) ∧
    (∀ e∉Set.range D.left, p.1 e=D.leftRest e) ∧
    (∀ e∉Set.range D.right, p.2 e=D.rightRest e)

theorem PairedTrace.build_matches (D : PairedTrace T L R) (u : UpCount D.cap) :
    D.matches (D.build u) := by
  refine ⟨?_,?_,?_⟩
  · intro t
    simp only [PairedTrace.build,slotOverlay_at]
    exact Nat.add_sub_of_le (Nat.le_of_lt_succ (u t).isLt)
  · intro e he
    exact slotOverlay_off D.left (fun t => (u t:ℕ)) D.leftRest e he
  · intro e he
    exact slotOverlay_off D.right (fun t => D.cap t-(u t:ℕ)) D.rightRest e he

/-- Exact enumeration of the complete paired-count fiber, including all
unqueried edges and every finite value allowed by each queried total. -/
def PairedTrace.fiberEquiv (D : PairedTrace T L R) :
    UpCount D.cap ≃ {p : (L → ℕ) × (R → ℕ) // D.matches p} :=
  { toFun := fun u => ⟨D.build u,D.build_matches u⟩
    invFun := fun p t => ⟨p.val.1 (D.left t), by have h := p.property.1 t; omega⟩
    left_inv := fun u => funext fun t => Fin.ext
      (slotOverlay_at D.left (fun t => (u t:ℕ)) D.leftRest t)
    right_inv := by
      intro p
      apply Subtype.ext
      let u : UpCount D.cap := fun t => ⟨p.val.1 (D.left t), by have h := p.property.1 t; omega⟩
      change D.build u=p.val
      apply Prod.ext
      · funext e
        change slotOverlay D.left (fun t => (u t:ℕ)) D.leftRest e=p.val.1 e
        by_cases he : e∈Set.range D.left
        · obtain ⟨t,rfl⟩ := he
          exact slotOverlay_at D.left (fun t => (u t:ℕ)) D.leftRest t
        · exact (slotOverlay_off D.left (fun t => (u t:ℕ)) D.leftRest e he).trans (p.property.2.1 e he).symm
      · funext e
        change slotOverlay D.right (fun t => D.cap t-(u t:ℕ)) D.rightRest e=p.val.2 e
        by_cases he : e∈Set.range D.right
        · obtain ⟨t,rfl⟩ := he
          rw [slotOverlay_at]
          have h := p.property.1 t
          change D.cap t-p.val.1 (D.left t)=p.val.2 (D.right t)
          omega
        · exact (slotOverlay_off D.right (fun t => D.cap t-(u t:ℕ)) D.rightRest e he).trans
            (p.property.2.2 e he).symm }

def currentFactor (J : ℝ) (n : ℕ) : ℝ := J^n/(Nat.factorial n : ℝ)

def unqueriedWeight {U : Type} [Fintype U] (f : T ↪ U) (J : U → ℝ) (rest : U → ℕ) :=
  ∏ e ∈ (Finset.univ.filter (fun e => e ∉ Set.range f)), currentFactor (J e) (rest e)

theorem currentW_overlay {U : Type} [Fintype U] [Fintype T] (f : T ↪ U)
    (J : U → ℝ) (a : T → ℕ) (rest : U → ℕ) :
    currentW J (slotOverlay f a rest)=currentW (J ∘ f) a*unqueriedWeight f J rest := by
  classical
  let s := (Finset.univ : Finset T).map f
  have hs (e : U) : e∈s ↔ e∈ Set.range f := by simp [s]
  change (∏ e : U, currentFactor (J e) (slotOverlay f a rest e)) = _
  rw [←Finset.prod_mul_prod_compl s]
  congr 1
  · rw [show s=(Finset.univ : Finset T).map f from rfl,Finset.prod_map]
    exact Finset.prod_congr rfl (fun t _ => congrArg (currentFactor _) (slotOverlay_at f a rest t))
  · unfold unqueriedWeight
    apply Finset.prod_congr
    · ext e
      simp [hs]
    · intro e he
      have hn : e∉Set.range f := by simpa [hs] using he
      exact congrArg (currentFactor _) (slotOverlay_off f a rest e hn)

def PairedTrace.commonWeight [Fintype L] [Fintype R] [Fintype T]
    (D : PairedTrace T L R) (J : L → ℝ) (K : R → ℝ) : ℝ :=
  unqueriedWeight D.left J D.leftRest *
    unqueriedWeight D.right K D.rightRest * currentW (J ∘ D.left) D.cap

/-- On one exact transcript, every distinguishable coloring carries the same
factorial weight. Unqueried couplings and currents need not match. -/
theorem PairedTrace.pairWeight_split [Fintype L] [Fintype R] [Fintype T]
    (D : PairedTrace T L R) (J : L → ℝ) (K : R → ℝ)
    (hJ : ∀ t, J (D.left t)=K (D.right t)) (u : UpCount D.cap) :
    currentW J (D.build u).1*currentW K (D.build u).2 =
      (∏ t, (Nat.choose (D.cap t) (u t : ℕ) : ℝ))*D.commonWeight J K := by
  have he : K ∘ D.right=J ∘ D.left := funext fun t => (hJ t).symm
  unfold PairedTrace.build PairedTrace.commonWeight
  rw [currentW_overlay,currentW_overlay,he]
  rw [mul_mul_mul_comm,←splitWeightsR (J ∘ D.left) D.cap u]
  ring

end SKCold.Current
end

#print axioms SKCold.Current.PairedTrace.fiberEquiv
#print axioms SKCold.Current.PairedTrace.pairWeight_split
