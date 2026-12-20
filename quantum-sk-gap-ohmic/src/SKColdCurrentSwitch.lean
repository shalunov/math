module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators Classical
namespace SKCold.Current

abbrev Parity := ZMod 2

theorem addSelf (a : Parity) : a + a = 0 := by
  fin_cases a <;> decide

theorem negSame (a : Parity) : -a = a:=
  neg_eq_of_add_eq_zero_left (addSelf a)

/-- A fixed-multiplicity edge multigraph. The edge label is retained even when two
    quotient orbits have the same endpoint pair. Each current copy is distinct. -/
def Copies {Label : Type} (k : Label → ℕ) := Σ e : Label, Fin (k e)

instance {Label : Type} [Fintype Label] (k : Label → ℕ) : Fintype (Copies k) :=
  inferInstanceAs (Fintype (Σ e : Label, Fin (k e)))

def chosenCopy {Label : Type} (k : Label → ℕ) (e : Label) (h : 0 < k e) :
    Copies k := ⟨e, ⟨0, h⟩⟩

theorem chosenCopy_label {Label : Type} (k : Label → ℕ) (e : Label) (h : 0 < k e) :
    (chosenCopy k e h).1 = e := rfl

variable {E V W : Type}

def siteParity (v : V) : V → Parity := fun w => if w = v then 1 else 0

def endpointParity (v w : V) : V → Parity := siteParity v + siteParity w

def parity [Fintype E] (src dst : E → V) (c : E → Parity) : V → Parity :=
  fun q => ∑ i : E, c i * endpointParity (src i) (dst i) q

theorem parity_add [Fintype E] (src dst : E → V) (c d : E → Parity) :
    parity src dst (c+d) = parity src dst c + parity src dst d := by
  funext q
  exact (by simp only [parity,Pi.add_apply,add_mul,Finset.sum_add_distrib])

def flipOne (i : E) : E → Parity := fun j => if j=i then 1 else 0

theorem parity_flipOne [Fintype E] (src dst : E → V) (i : E) :
    parity src dst (flipOne i) = endpointParity (src i) (dst i) := by
  classical
  funext q
  unfold parity
  rw [Finset.sum_eq_single i]
  · simp [flipOne]
  · intro j _ h
    simp [flipOne,h]
  · simp

/-- A path through selected distinguishable copies with either orientation.
No simple-path hypothesis is required for the parity switching identity. -/
inductive CopyWalk (src dst : E → V) : V → V → Type
  | nil (v) : CopyWalk src dst v v
  | step {a b z} (i : E) (ok : (src i=a ∧ dst i=b) ∨ (src i=b ∧ dst i=a))
      (p : CopyWalk src dst b z) : CopyWalk src dst a z

def CopyWalk.mask {src dst : E → V} {a z : V} (p : CopyWalk src dst a z) : E → Parity :=
  match p with
  | .nil _ => 0
  | .step i _ tail => flipOne i + tail.mask

theorem endpointPar_telescopes (a b c : V) :
    endpointParity a b + endpointParity b c = endpointParity a c := by
  funext q
  change siteParity a q + siteParity b q + (siteParity b q + siteParity c q)
    = siteParity a q + siteParity c q
  calc
    _ = siteParity a q + (siteParity b q + siteParity b q) + siteParity c q := by abel
    _ = _ := by rw [addSelf,add_zero]

theorem CopyWalk.parity_mask [Fintype E] {src dst : E → V} {a z : V}
    (p : CopyWalk src dst a z) : parity src dst p.mask = endpointParity a z := by
  classical
  induction p with
  | nil v =>
    simp only [CopyWalk.mask]
    ext q
    simp [parity,endpointParity,addSelf]
  | @step a b z i ok p ih =>
    rw [CopyWalk.mask,parity_add,parity_flipOne,ih]
    rcases ok with ⟨hs,hd⟩|⟨hs,hd⟩
    · rw [hs,hd,endpointPar_telescopes]
    · rw [hs,hd,show endpointParity b a=endpointParity a b from add_comm _ _,
        endpointPar_telescopes]

def CopyWalk.project {src dst : E → V} (π : V → W) {a z : V} (p : CopyWalk src dst a z) :
    CopyWalk (π ∘ src) (π ∘ dst) (π a) (π z) :=
  match p with
  | .nil v => .nil (π v)
  | .step i ok tail => .step i
      (ok.elim (fun h => Or.inl ⟨congrArg π h.1, congrArg π h.2⟩)
        (fun h => Or.inr ⟨congrArg π h.1, congrArg π h.2⟩))
      (tail.project π)

theorem CopyWalk.project_mask {src dst : E → V} (π : V → W) {a z : V}
    (p : CopyWalk src dst a z) : (p.project π).mask = p.mask := by
  induction p with
  | nil => rfl
  | step i _ p ih => simp only [CopyWalk.project,CopyWalk.mask,ih]

def complement (c : E → Parity) : E → Parity := fun i => 1-c i

theorem complement_apply_add (c d : E → Parity) :
    complement (c+d) = complement c + d := by
  funext i
  change 1-(c i+d i) = 1-c i+d i
  rw [sub_add_eq_sub_sub, sub_eq_add_neg (1-c i), negSame]

theorem addTwice (c d : E → Parity) : c+d+d=c := by
  funext i
  change c i + d i + d i = c i
  rw [add_assoc, addSelf, add_zero]

/-- Exact source switching on a fixed transcript's chosen lifted path.
    The complementary upstairs/downstairs assignments share the same combined
    multiplicities. Both endpoint parities are changed on the actual projection. -/
theorem recolor_switches_both [Fintype E] {src dst : E → V} (π : V → W)
    {a z : V} (p : CopyWalk src dst a z) (c : E → Parity) :
    parity src dst (c+p.mask) = parity src dst c + endpointParity a z ∧
    parity (π ∘ src) (π ∘ dst) (complement (c+p.mask)) =
      parity (π ∘ src) (π ∘ dst) (complement c) + endpointParity (π a) (π z) := by
  constructor
  · rw [parity_add,p.parity_mask]
  · rw [complement_apply_add,parity_add,←p.project_mask π,(p.project π).parity_mask]

def Sectors [Fintype E] (src dst : E → V) (π : V → W)
    (a : V → Parity) (b : W → Parity) :=
  {c : E → Parity // parity src dst c = a ∧ parity (π ∘ src) (π ∘ dst) (complement c) = b}

/-- Exact count-preserving switch in a fixed multiplicity/selected-path block.
The upstairs and downstairs total sum for every parallel edge label is retained. -/
def recolorEquiv [Fintype E] {src dst : E → V} (π : V → W)
    {a z : V} (p : CopyWalk src dst a z) (A : V → Parity) (B : W → Parity) :
    Sectors src dst π A B ≃ Sectors src dst π (A+endpointParity a z)
      (B+endpointParity (π a) (π z)) := by
  refine {
    toFun := fun c => ⟨c.val+p.mask, ?_⟩
    invFun := fun c => ⟨c.val+p.mask, ?_⟩
    left_inv := fun c => Subtype.ext (addTwice c.val p.mask)
    right_inv := fun c => Subtype.ext (addTwice c.val p.mask) }
  · obtain ⟨hu,hd⟩ := recolor_switches_both π p c.val
    exact ⟨hu.trans (congrArg (· + _) c.property.1),
      hd.trans (congrArg (· + _) c.property.2)⟩
  · obtain ⟨hu,hd⟩ := recolor_switches_both π p c.val
    exact ⟨hu.trans ((congrArg (· + _) c.property.1).trans (addTwice _ _)),
      hd.trans ((congrArg (· + _) c.property.2).trans (addTwice _ _))⟩

theorem source_card_eq [Fintype E] {src dst : E → V} (π : V → W)
    {a z : V} (p : CopyWalk src dst a z) (A : V → Parity) (B : W → Parity) :
    Nat.card (Sectors src dst π A B) =
      Nat.card (Sectors src dst π (A+endpointParity a z)
        (B+endpointParity (π a) (π z))) :=
  Nat.card_congr (recolorEquiv π p A B)

/-- Current counts along each original labeled orbit. Summed over the two
colors, the multiplicity is exactly k even with parallel endpoint pairs. -/
def orbitCurrent {Label : Type} (k : Label → ℕ) (c : Copies k → Parity) (e : Label) : ℕ :=
  ∑ i : Fin (k e), (c ⟨e,i⟩).val

theorem val_complement (a : Parity) : a.val+(1-a).val=1 := by
  fin_cases a <;> decide

theorem orbitCurrent_total {Label : Type} (k : Label → ℕ) (c : Copies k → Parity)
    (e : Label) : orbitCurrent k c e + orbitCurrent k (complement c) e = k e := by
  simp [orbitCurrent,←Finset.sum_add_distrib,complement,val_complement]

/-- The source direction in eq:sk-cover-lattice, cut down to one fixed explored
tree path and its fixed combined multiplicities. -/
theorem empty_downstairs_pair_switch [Fintype E] {src dst : E → V} (π : V → W)
    {a z : V} (p : CopyWalk src dst a z) :
    Nat.card (Sectors src dst π 0 (endpointParity (π a) (π z))) =
      Nat.card (Sectors src dst π (endpointParity a z) 0) := by
  have hz : endpointParity (π a) (π z)+endpointParity (π a) (π z)=0 :=
    funext fun q => addSelf _
  simpa only [zero_add,hz] using source_card_eq π p 0 (endpointParity (π a) (π z))

/-- Weight identity at a fixed edge label and fixed total multiplicity. Uniform
colorings reproduce precisely the product of the two factorial weights. -/
theorem factorial_split (J : ℝ) (m n : ℕ) :
    (Nat.choose (m+n) m : ℝ) * (J^(m+n)/(Nat.factorial (m+n) : ℝ)) =
      (J^m/(Nat.factorial m : ℝ))*(J^n/(Nat.factorial n : ℝ)) := by
  have hm : (Nat.factorial m : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hn : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hmn : (Nat.factorial (m+n) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m+n)
  have h : (Nat.choose (m+n) m : ℝ)*(Nat.factorial m : ℝ)*(Nat.factorial n : ℝ) =
      (Nat.factorial (m+n) : ℝ) := by
    rw [Nat.choose_symm_add]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial m n
  rw [pow_add]
  field_simp [hm,hn,hmn]
  linear_combination (J^m*J^n) * h

end SKCold.Current
end

#print axioms SKCold.Current.CopyWalk.parity_mask
#print axioms SKCold.Current.recolor_switches_both
#print axioms SKCold.Current.source_card_eq
#print axioms SKCold.Current.factorial_split
#print axioms SKCold.Current.orbitCurrent_total
#print axioms SKCold.Current.empty_downstairs_pair_switch
