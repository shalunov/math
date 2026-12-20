module
public import SKColdPhysicalTracePartition

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Classical ENNReal BigOperators
namespace SKCold.Current

def keySigmaEquiv {X Q : Type} (key : X → Q) : X ≃ Σ q : Q, {p : X // key p=q} :=
  { toFun := fun p => ⟨key p,⟨p,rfl⟩⟩
    invFun := fun p => p.2.val
    left_inv := fun _ => rfl
    right_inv := fun ⟨q,p⟩ => by
      apply Sigma.ext p.property
      refine (Subtype.heq_iff_coe_eq ?_).2 rfl
      intro x
      change (key x=key p.val) ↔ key x=q
      rw [p.property] }

def classSum {X Q : Type} (key : X → Q) (q : Q) (w : X → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' p : {p : X // key p=q}, w p.val

theorem disjoint_key_tsum {X Q : Type} (key : X → Q) (w : X → ℝ≥0∞) :
    (∑' p : X,w p) = ∑' q : Q,classSum key q w := by
  let f := fun p : (Σ q : Q, {p : X // key p=q}) => w p.2.val
  change (∑' p : X, f ((keySigmaEquiv key) p)) = _
  rw [(keySigmaEquiv key).tsum_eq f,ENNReal.tsum_sigma']
  rfl

def sectorCurrent (Z V : Type) [Fintype Z] (src dst : Z → V) (J : Z → ℝ)
    (A : V → Parity) : ℝ≥0∞ :=
  ∑' m : Z → ℕ, ENNReal.ofReal (if natParity src dst m=A then currentW J m else 0)

theorem sectorProduct {L E V W : Type} [Fintype L] [Fintype E]
    (lSrc lDst : L → V) (rSrc rDst : E → W) {J : L → ℝ} {K : E → ℝ}
    (hJ : ∀ e,0≤J e) (A : V → Parity) (B : W → Parity) :
    (∑' p : (L → ℕ) × (E → ℕ), ENNReal.ofReal
      (if natParity lSrc lDst p.1=A ∧ natParity rSrc rDst p.2=B then
        currentW J p.1 * currentW K p.2 else 0)) =
      sectorCurrent L V lSrc lDst J A * sectorCurrent E W rSrc rDst K B := by
  let f := fun m : L → ℕ => ENNReal.ofReal (if natParity lSrc lDst m=A then currentW J m else 0)
  let g := fun n : E → ℕ => ENNReal.ofReal (if natParity rSrc rDst n=B then currentW K n else 0)
  calc
    _ = ∑' p : (L → ℕ) × (E → ℕ), f p.1*g p.2 := by
      apply tsum_congr
      intro p
      by_cases ha : natParity lSrc lDst p.1=A <;> by_cases hb : natParity rSrc rDst p.2=B
      · simp [f,g,ha,hb,ENNReal.ofReal_mul (currentW_nonneg hJ _)]
      · simp [f,g,ha,hb]
      · simp [f,g,ha,hb]
      · simp [f,g,ha,hb]
    _ = _ := by
      rw [ENNReal.tsum_prod (f := fun m n => f m*g n)]
      simp only [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,sectorCurrent,f,g]

section Cover

variable {E C L : Type} [Fintype E] [Fintype L] {r : ℕ}
variable (orbit : E → Orbit r) (tag : E → C)
  (hloop : ∀ e,(orbit e).finish ≠ (orbit e).start)
  (hOT : Function.Injective (fun e => (orbit e,tag e)))
  (lineLabel : L ↪ TaggedLineKey C)
  (cover : ∀ m n, ∀ i : actualSlots orbit tag lineLabel m n,
    ∃ e : L, lineLabel e=slotKey orbit tag lineLabel m n i)

include hloop hOT cover in
/-- Full finite weighted covering inequality for the literal labeled
line/cycle graphs, before taking a spin normalization. There is no cap on
either original current. The only geometric hypothesis is that the true
finite line graph includes every queried lifted edge. -/
theorem physical_lattice_sector_cover (Coup : ℕ → C → ℝ)
    (hC : ∀ d c, 0≤Coup d c) (b : ZMod r) :
    let J := fun e => Coup (lineLabel e).1.2 (lineLabel e).2
    let K := fun e => Coup (orbit e).displacement (tag e)
    sectorCurrent L ℤ (lineSrc lineLabel) (lineDst lineLabel) J 0 *
      sectorCurrent E (ZMod r) (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) K (endpointParity 0 b)
      ≤ ∑' z : {z : ℤ // project r z=b},
          sectorCurrent L ℤ (lineSrc lineLabel) (lineDst lineLabel) J (endpointParity 0 z.val) *
          sectorCurrent E (ZMod r) (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) K 0 := by
  let J := fun e => Coup (lineLabel e).1.2 (lineLabel e).2
  let K := fun e => Coup (orbit e).displacement (tag e)
  let key := taggedClass orbit tag lineLabel
  let la := natParity (lineSrc lineLabel) (lineDst lineLabel)
  let ca := natParity (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit)
  let before := fun p : (L → ℕ) × (E → ℕ) => la p.1=0 ∧ ca p.2=endpointParity 0 b
  let after := fun (z : {z : ℤ // project r z=b}) (p : (L → ℕ) × (E → ℕ)) =>
      la p.1=endpointParity 0 z.val ∧ ca p.2=0
  let mass := fun (P : (L → ℕ) × (E → ℕ) → Prop) (p : (L → ℕ) × (E → ℕ)) =>
    ENNReal.ofReal (if P p then currentW J p.1*currentW K p.2 else 0)
  have JM : ∀ e, 0≤J e := fun _ => hC _ _
  have KM : ∀ e, 0≤K e := fun _ => hC _ _
  have hs : (∑' p, mass before p) =
    sectorCurrent L ℤ (lineSrc lineLabel) (lineDst lineLabel) J 0 *
      sectorCurrent E (ZMod r) (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) K (endpointParity 0 b) := by
    refine Eq.trans ?_ (sectorProduct (lineSrc lineLabel) (lineDst lineLabel) (Orbit.start ∘ orbit)
      (Orbit.finish ∘ orbit) (J := J) (K := K) JM 0 (endpointParity 0 b))
    apply tsum_congr
    intro p
    unfold mass before la ca
    split_ifs <;> rfl
  have ht (z : {z : ℤ // project r z=b}) : (∑' p, mass (after z) p) =
    sectorCurrent L ℤ (lineSrc lineLabel) (lineDst lineLabel) J (endpointParity 0 z.val) *
      sectorCurrent E (ZMod r) (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) K 0 := by
    refine Eq.trans ?_ (sectorProduct (lineSrc lineLabel) (lineDst lineLabel) (Orbit.start ∘ orbit)
      (Orbit.finish ∘ orbit) (J := J) (K := K) JM (endpointParity 0 z.val) 0)
    apply tsum_congr
    intro p
    unfold mass after la ca
    split_ifs <;> rfl
  have each (q : TraceClass E L r) :
      classSum key q (mass before) ≤ ∑' z : {z : ℤ // project r z=b}, classSum key q (mass (after z)) := by
    by_cases h : ∃ p : {p // key p=q}, before p.val
    · obtain ⟨p,hp⟩ := h
      let D := actualPairedTrace orbit tag hloop hOT lineLabel p.val.1 p.val.2 (cover p.val.1 p.val.2)
      obtain ⟨z,hz,he⟩ := actualTrace_weighted_cover_switch orbit tag hloop hOT lineLabel
        p.val.1 p.val.2 (cover p.val.1 p.val.2) Coup hp.2
      let z' : {z : ℤ // project r z=b} := ⟨z,hz⟩
      have eqFor (P : (L → ℕ) × (E → ℕ) → Prop) :
          classSum key q (mass P) = ENNReal.ofReal (D.filteredMass J K (fun u => P (D.build u))) := by
        exact (congrArg (fun w => classSum key w (mass P)) p.property.symm).trans
          (actualKeyFiber_mass orbit tag hloop hOT lineLabel p.val.1 p.val.2
            (cover p.val.1 p.val.2) J K JM KM P)
      have heq : classSum key q (mass before)=classSum key q (mass (after z')) :=
        (eqFor before).trans ((congrArg ENNReal.ofReal he).trans (eqFor (after z')).symm)
      exact le_of_eq heq |>.trans
        (ENNReal.le_tsum (f := fun z : {z : ℤ // project r z=b} =>
          classSum key q (mass (after z))) z')
    · have hn (p : {p // key p=q}) : mass before p.val=0 := by
        unfold mass
        simp [show ¬before p.val from fun hh => h ⟨p,hh⟩]
      simp only [classSum,hn,tsum_zero,zero_le]
  calc
    _ = ∑' p, mass before p := hs.symm
    _ = ∑' q, classSum key q (mass before) := disjoint_key_tsum key _
    _ ≤ ∑' q, ∑' z : {z : ℤ // project r z=b}, classSum key q (mass (after z)) :=
      ENNReal.tsum_le_tsum each
    _ = ∑' z : {z : ℤ // project r z=b}, ∑' q, classSum key q (mass (after z)) := ENNReal.tsum_comm
    _ = _ := tsum_congr fun z => (disjoint_key_tsum key (mass (after z))).symm.trans (ht z)

end Cover
end SKCold.Current
end

#print axioms SKCold.Current.disjoint_key_tsum
#print axioms SKCold.Current.physical_lattice_sector_cover
