import MBV.TailCases
import MBV.TailCompose
import MBV.TailTable

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {ρ θ k a b : Cardinal.{u}} {P J : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage
local notation "B" => PosetRO P
local notation "N" => Name B
local notation "I" => CardTail ρ k true

/-- The fixed family of injections for an earlier and a later entry. -/
def AddressBank (e : V b → V a → V b → B) : Prop :=
  (∀ j, Functional (e j)) ∧ (∀ j i l y, i ≠ l → Disjoint (e j i y) (e j l y)) ∧
  ∀ F : V a → V b → B, Functional F →
    ∃ read : V b → B, (⨆ j, read j) = ⊤ ∧ (∀ j l, j ≠ l → Disjoint (read j) (read l)) ∧
      ∃ g : V a → V a → B, Functional g ∧
        ∀ j x i y, read j ⊓ g x i ⊓ e j i y ≤ F x y

def entryBit (b : Cardinal.{u}) (X : N) (v w : V b) : B :=
  mem (pair (check (ordLabel b.ord v)) (check (ordLabel b.ord w))) X

/-- The earlier slots are read in the b-chart by m. The choice read
is shared by all those slots. Each records one preimage g. The last
equality is the induced adjacency test in both directions. -/
def AddressRead (c : B) (U H E : N) (e : V b → V a → V b → B)
    (f : V b → V b → B) (m : V a → V b → B) : Prop :=
  ∃ read : V b → B, (⨆ j, read j) = ⊤ ∧
    (∀ j l, j ≠ l → Disjoint (read j) (read l)) ∧
    ∃ g : V a → V a → B, Functional g ∧
      ∀ j x i y v,
        let d := c ⊓ (read j ⊓ g x i ⊓ e j i y) ⊓ m x v
        d ≤ assignedPairRead (ordLabel b.ord) E v (check (ordLabel b.ord y)) ∧
        ∀ w z, d ⊓ f w z ⊓ entryBit b U v w = d ⊓ f w z ⊓ entryBit b H y z

theorem AddressBank.apply {c : B} {U H E : N} {e : V b → V a → V b → B}
    (bank : AddressBank e) (h : EmbeddingAt (ordLabel b.ord) c U H E)
    {f : V b → V b → B} (ff : Functional f)
    (eq : ∀ v y, c ⊓ f v y = c ⊓ assignedPairRead (ordLabel b.ord) E v (check (ordLabel b.ord y)))
    {m : V a → V b → B} (hm : Functional m) : AddressRead c U H E e f m := by
  obtain ⟨read,tot,sep,g,fg,addr⟩ := bank.2.2 _ (ff.after hm)
  refine ⟨read,tot,sep,g,fg,?_⟩
  intro j x i y v
  let d := c ⊓ (read j ⊓ g x i ⊓ e j i y) ⊓ m x v
  have dc : d ≤ c := inf_le_left.trans inf_le_left
  have dv : d ≤ f v y :=
    (le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans (addr j x i y)))).trans
      (hm.at_row (f := f) x v y)
  have left := (le_inf dc dv).trans_eq (eq v y)
  refine ⟨left.trans inf_le_right,?_⟩
  intro w z
  have right := (inf_le_inf dc (le_refl (f w z))).trans_eq (eq w z)
  have le := le_inf (inf_le_left.trans left) (right.trans inf_le_right)
  have sign := h.signs v w (check (ordLabel b.ord y)) (check (ordLabel b.ord z))
  exact (congrArg (· ⊓ entryBit b U v w) (inf_eq_left.mpr le).symm).trans
    ((inf_assoc _ _ _).trans ((congrArg (d ⊓ f w z ⊓ ·) sign).trans
    ((inf_assoc _ _ _).symm.trans (congrArg (· ⊓ entryBit b H y z) (inf_eq_left.mpr le)))))

/-- Augment a tuple family by fixed address banks. For each joint
request one j and one refinement work across every pair of entries.
All accesses are to the same D and the same embedding names E. -/
def AddressedCover (P J : Type u) [Preorder P] (ρ k : Cardinal.{u}) (d : PosetRO P) : Prop :=
  let T := CardTail ρ k true
  ∃ D : J → T → Name (PosetRO P),
    (∀ j i, GraphAt (ordLabel (entry i).ord) ⊤ (D j i)) ∧
    ∃ e : ∀ i l : T, entry i < entry l →
        V (entry l) → V (entry i) → V (entry l) → PosetRO P,
      (∀ i l h, AddressBank (e i l h)) ∧
      ∀ (c : PosetRO P) (U : T → Name (PosetRO P)),
        (∀ i, GraphAt (ordLabel (entry i).ord) c (U i)) →
        ∀ p : P, condition p ≤ d → condition p ≤ c →
          ∃ q ≤ p, ∃ j, ∃ E : T → Name (PosetRO P), ∀ l,
            EmbeddingAt (ordLabel (entry l).ord) (condition q) (U l) (D j l) (E l) ∧
            ∃ f : V (entry l) → V (entry l) → PosetRO P, Functional f ∧
            (∀ v y, condition q ⊓ f v y =
              condition q ⊓ assignedPairRead (ordLabel (entry l).ord) (E l) v
                (check (ordLabel (entry l).ord y))) ∧
            ∀ (i : T) (h : entry i < entry l) (m : V (entry i) → V (entry l) → PosetRO P),
              Functional m → AddressRead (condition q) (U l) (D j l) (E l) (e i l h) f m

theorem MenuTail.addressed (mt : MenuTail P ρ θ k) (hk : θ ≤ k) {d : B} :
    TupleCover P J (@entry ρ k true) d ↔ AddressedCover P J ρ k d := by
  constructor
  · rintro ⟨D,hD,cov⟩
    have banks (i l : I) (h : entry i < entry l) :
        ∃ e : V (entry l) → V (entry i) → V (entry l) → B, AddressBank e :=
      (mt _ l.property.1 l.property.2.1 (l.property.2.2 rfl)).2.1.2
        (entry i) (hk.trans i.property.1) h
    choose e he using banks
    refine ⟨D,hD,e,he,?_⟩
    intro c U hU p hd hp
    obtain ⟨q,hq,j,E,hE⟩ := cov c U hU p hd hp
    refine ⟨q,hq,j,E,?_⟩
    intro l
    obtain ⟨f,ff,eq⟩ := (hE l).table (ordLabel_inj _)
    exact ⟨hE l,f,ff,eq,fun i h _ hm => (he i l h).apply (hE l) ff eq hm⟩
  · rintro ⟨D,hD,_,_,cov⟩
    refine ⟨D,hD,?_⟩
    intro c U hU p hd hp
    obtain ⟨q,hq,j,E,hE⟩ := cov c U hU p hd hp
    exact ⟨q,hq,j,E,fun l => (hE l).1⟩

/-- In particular the family obtained from the image of the root
can be used directly, with exactly the original index and context. -/
theorem NamedValCover.addressed {α : Ordinal.{u}} {d : B} {l : Levels ρ}
    (h : NamedValCover l J d) (hr : ρ.IsSingular) (he : ℵ_ α = ρ)
    (hk : α.card + ℵ₀ < k) (hρ : k < ρ) (mt : MenuTail P ρ (α.card + ℵ₀) k) :
    AddressedCover P (J × V ρ) ρ k d :=
  (mt.addressed hk.le).mp (h.tail_transport hr he hk hρ true)

#print axioms AddressBank.apply
#print axioms MenuTail.addressed
#print axioms NamedValCover.addressed
end MixedBV
end
