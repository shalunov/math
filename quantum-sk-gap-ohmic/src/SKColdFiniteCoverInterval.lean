module
public import SKColdPhysicalLatticeCover
public import Mathlib.Data.Int.Interval

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Classical ENNReal BigOperators
namespace SKCold.Current

variable {E C : Type} [Fintype E] [Fintype C] {r D : ℕ} [NeZero r]

def coverRadius (r D : ℕ) : ℤ := (r:ℤ)*(D:ℤ)
def lineSites (r D : ℕ) : Finset ℤ := Icc (-coverRadius r D) (coverRadius r D)

def lineKeys (C : Type) [Fintype C] (r D : ℕ) : Finset (TaggedLineKey C) :=
  ((lineSites r D).product (Finset.range (D+1))).product univ |>.filter
    (fun e => e.1.1+(e.1.2:ℤ)∈lineSites r D)

abbrev LineIndex (C : Type) [Fintype C] (r D : ℕ) := ↥(lineKeys C r D)

def finiteLineLabels (C : Type) [Fintype C] (r D : ℕ) :
    LineIndex C r D ↪ TaggedLineKey C := ⟨Subtype.val,Subtype.val_injective⟩

def lineSiteEmbed (r D : ℕ) : ↥(lineSites r D) ↪ ℤ := ⟨Subtype.val,Subtype.val_injective⟩

omit [NeZero r] in
theorem lineSrc_mem (e : LineIndex C r D) :
    lineSrc (finiteLineLabels C r D) e∈lineSites r D :=
  (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp e.property).1).1).1

omit [NeZero r] in
theorem lineDst_mem (e : LineIndex C r D) :
    lineDst (finiteLineLabels C r D) e∈lineSites r D :=
  (Finset.mem_filter.mp e.property).2

def finiteLineSrc (e : LineIndex C r D) : ↥(lineSites r D) :=
  ⟨lineSrc (finiteLineLabels C r D) e,lineSrc_mem e⟩

def finiteLineDst (e : LineIndex C r D) : ↥(lineSites r D) :=
  ⟨lineDst (finiteLineLabels C r D) e,lineDst_mem e⟩

/-- The literal finite interval promised by integer path lifting contains
every queried key, including both endpoints and the full distinct label. -/
theorem finiteLine_cover (orbit : E → Orbit r) (tag : E → C)
    (hD : ∀ e,(orbit e).displacement≤D)
    (m : LineIndex C r D → ℕ) (n : E → ℕ)
    (i : actualSlots orbit tag (finiteLineLabels C r D) m n) :
    ∃ e : LineIndex C r D, finiteLineLabels C r D e=
      slotKey orbit tag (finiteLineLabels C r D) m n i := by
  let L := finiteLineLabels C r D
  let q := (actualRows orbit tag L m n).get i
  have hq : q∈(taggedLog orbit tag (embedCurrent L m) n).2 := List.get_mem _ i
  have hw := physical_key_window (orbit := orbit) (D := D) (score := taggedScore orbit tag (embedCurrent L m) n)
    hD (Fintype.card E) 0 hq
  refine ⟨⟨taggedKey orbit tag q,?_⟩,rfl⟩
  have h1 : (taggedKey orbit tag q).1.1∈lineSites r D :=
    Finset.mem_Icc.mpr (abs_le.mp hw.1)
  have h2 : (taggedKey orbit tag q).1.1+((taggedKey orbit tag q).1.2:ℤ)∈lineSites r D :=
    Finset.mem_Icc.mpr (abs_le.mp hw.2)
  have h3 : (taggedKey orbit tag q).1.2 ∈ Finset.range (D+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hD q.2.1))
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h1,h3⟩,Finset.mem_univ _⟩,h2⟩

theorem finiteInterval_sector_cover (orbit : E → Orbit r) (tag : E → C)
    (hloop : ∀ e,(orbit e).finish ≠ (orbit e).start)
    (hOT : Function.Injective (fun e => (orbit e,tag e)))
    (hD : ∀ e,(orbit e).displacement≤D)
    (Coup : ℕ → C → ℝ) (hC : ∀ d c,0≤Coup d c) (b : ZMod r) :
    let L := finiteLineLabels C r D
    let J := fun e => Coup (L e).1.2 (L e).2
    let K := fun e => Coup (orbit e).displacement (tag e)
    sectorCurrent (LineIndex C r D) ℤ (lineSrc L) (lineDst L) J 0 *
      sectorCurrent E (ZMod r) (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) K (endpointParity 0 b)
      ≤ ∑' z : {z : ℤ // project r z=b},
          sectorCurrent (LineIndex C r D) ℤ (lineSrc L) (lineDst L) J (endpointParity 0 z.val) *
          sectorCurrent E (ZMod r) (Orbit.start ∘ orbit) (Orbit.finish ∘ orbit) K 0 :=
  physical_lattice_sector_cover orbit tag hloop hOT (finiteLineLabels C r D)
    (finiteLine_cover orbit tag hD) Coup hC b

end SKCold.Current
end

#print axioms SKCold.Current.finiteLine_cover
#print axioms SKCold.Current.finiteInterval_sector_cover
