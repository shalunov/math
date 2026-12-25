import IUGregoryActualNativeBoundedNatAdd
import Lean.Elab.Tactic.Omega

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

/-- Embed one named tuple in width n+n: the left side preserves
old free positions, the right side shifts them; on either side
the opened bound slots keep their relative place above the new
base. -/
def doubleNamedSlot (left : Bool) (n depth : ℕ) (i : Fin (n+depth)) :
    Fin (n+n+depth) :=
  if h : left=true ∧ i.val<n then ⟨i.val,by omega⟩
  else ⟨i.val+n,by have hi := i.isLt; omega⟩

theorem doubleNamedSlot_val (left : Bool) (n depth : ℕ) (i : Fin (n+depth)) :
    (doubleNamedSlot left n depth i).val =
      if left=true ∧ i.val<n then i.val else i.val+n := by
  unfold doubleNamedSlot
  split <;> rfl

theorem doubleNamedSlot_castSucc (left : Bool) (n depth : ℕ) (i : Fin (n+depth)) :
    doubleNamedSlot left n (depth+1) i.castSucc =
      (doubleNamedSlot left n depth i).castSucc := by
  apply Fin.ext
  rw [doubleNamedSlot_val]
  change (if left=true ∧ i.val<n then i.val else i.val+n)=(doubleNamedSlot left n depth i).val
  exact (doubleNamedSlot_val left n depth i).symm

theorem doubleNamedSlot_last (left : Bool) (n depth : ℕ) :
    doubleNamedSlot left n (depth+1) (Fin.last (n+depth)) = Fin.last (n+n+depth) := by
  apply Fin.ext
  rw [doubleNamedSlot_val]
  change (if left=true ∧ n+depth<n then n+depth else n+depth+n)=n+n+depth
  rw [ite_eq_right (by omega)]
  omega

theorem snoc_comp_doubleNamedSlot {X : Type u} (left : Bool) (n depth : ℕ)
    (t : Fin (n+n+depth)→X) (a : X) :
    Fin.snoc t a ∘ doubleNamedSlot left n (depth+1) =
      Fin.snoc (t ∘ doubleNamedSlot left n depth) a := by
  funext i
  refine Fin.lastCases ?_ (fun j=>?_ ) i
  · simp only [Function.comp_apply, Fin.snoc_last]
    exact (congrArg (Fin.snoc t a : Fin (n+n+(depth+1)) → X)
      (doubleNamedSlot_last left n depth)).trans (Fin.snoc_last _ _)
  · simp only [Function.comp_apply,doubleNamedSlot_castSucc,Fin.snoc_castSucc]

namespace DeltaFormula

/-- Locate the input's witness in one actual finite certificate
bank, then read that occurrence of variable addition. -/
def rawAddBankValueF {n : ℕ} (om base x y bank : Fin n) : DeltaFormula n :=
  bExists bank (fun p row => bindActualPair row (fun q source cert =>
    (DeltaFormula.equal source (q (p x))).and
      (rawNatAddF (q (p om)) (q (p x)) (q (p base)) (q (p y)) cert)))

theorem realize_rawAddBankValueF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ x y,(∀ u,rawMem E u x ↔ rawMem E u y)→x=y)
    {n : ℕ} (om base x y bank : Fin n) (v : Fin n→ℕ) (hOm : v om=omega)
    {n₀ ix iy : ℕ} (hBase : v base=nums n₀) (hX : v x=nums ix) (hY : v y=nums iy) :
    (rawAddBankValueF om base x y bank).realize (rawMem E) v ↔
      ∃ cert, RawRunValue (rawMem E) (v bank) (nums ix) cert ∧
        RawNatAddCertificate (rawMem E) (nums ix) (nums n₀) (nums iy) cert (nums 0) (nums 1) (nums 2) := by
  let R := rawMem E
  let read (q : Fin (n+1)→Fin (n+1+4)) (source cert : Fin (n+1+4)) :=
    (DeltaFormula.equal source (q x.castSucc)).and
      (rawNatAddF (q om.castSucc) (q x.castSucc) (q base.castSucc) (q y.castSucc) cert)
  let P (source cert : ℕ) : Prop :=
    source=nums ix ∧
      RawNatAddCertificate R (nums ix) (nums n₀) (nums iy) cert (nums 0) (nums 1) (nums 2)
  have tail (row : ℕ) :
      (bindActualPair (Fin.last n) read).realize R (Fin.snoc v row) ↔
      ∃ source cert, ModelsSetPair R row source cert ∧ P source cert := by
    simpa only [Fin.snoc_last] using
      realize_bindActualPair_of_exactRead R (Fin.last n) read (Fin.snoc v row) P
        (fun i source j cert => by
          let t : Fin (n+1+4)→ℕ :=
            Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v row) i) source) j) cert
          have hOm' : t om.castSucc.castSucc.castSucc.castSucc.castSucc=omega := by
            simpa only [t,Fin.snoc_castSucc] using hOm
          simp only [read,DeltaFormula.realize]
          have main' := realize_rawNatAddF H ext
            om.castSucc.castSucc.castSucc.castSucc.castSucc
            x.castSucc.castSucc.castSucc.castSucc.castSucc
            base.castSucc.castSucc.castSucc.castSucc.castSucc
            y.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (n+4)) t hOm'
          change (t (Fin.last (n+2)).castSucc.castSucc=t x.castSucc.castSucc.castSucc.castSucc.castSucc ∧
            (rawNatAddF om.castSucc.castSucc.castSucc.castSucc.castSucc
              x.castSucc.castSucc.castSucc.castSucc.castSucc base.castSucc.castSucc.castSucc.castSucc.castSucc
              y.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (n+4))).realize R t) ↔ P source cert
          rw [main']
          simp only [t,P,hX,hY,hBase,Fin.snoc_castSucc,Fin.snoc_last]
          exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,
            ⟨⟨(H.2.2 _).mpr ⟨ix,rfl⟩,(H.2.2 _).mpr ⟨n₀,rfl⟩,(H.2.2 _).mpr ⟨iy,rfl⟩⟩,h.2⟩⟩⟩)
  rw [rawAddBankValueF,realize_bExists]
  change (∃ row, R row (v bank) ∧ (bindActualPair (Fin.last n) read).realize R (Fin.snoc v row)) ↔ _
  simp only [tail, P]
  constructor
  · rintro ⟨row,hrow,source,cert,hpair,e,ok⟩
    exact ⟨cert,⟨row,hrow,e ▸ hpair⟩,ok⟩
  · rintro ⟨cert,⟨row,hrow,hpair⟩,ok⟩
    exact ⟨row,hrow,nums ix,cert,hpair,rfl,ok⟩

def rawDoubleNamedSlotStepF {n : ℕ} (left : Bool) (om base x y bank : Fin n) : DeltaFormula n :=
  if left then
    ((DeltaFormula.mem x base).and (DeltaFormula.equal x y)).bOr
      ((DeltaFormula.mem x base).neg.and (rawAddBankValueF om base x y bank))
  else rawAddBankValueF om base x y bank

theorem realize_rawDoubleNamedSlotStepF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ x y,(∀ u,rawMem E u x ↔ rawMem E u y)→x=y)
    {n : ℕ} (left : Bool) (om base x y bank : Fin n) (v : Fin n→ℕ) (hOm : v om=omega)
    {n₀ ix iy : ℕ} (hBase : v base=nums n₀) (hX : v x=nums ix) (hY : v y=nums iy) :
    (rawDoubleNamedSlotStepF left om base x y bank).realize (rawMem E) v ↔
      if left=true ∧ ix<n₀ then ix=iy else
        ∃ cert, RawRunValue (rawMem E) (v bank) (nums ix) cert ∧
          RawNatAddCertificate (rawMem E) (nums ix) (nums n₀) (nums iy) cert (nums 0) (nums 1) (nums 2) := by
  have eq : nums ix=nums iy ↔ ix=iy := H.nat_injective.eq_iff
  have read := realize_rawAddBankValueF H ext om base x y bank v hOm hBase hX hY
  cases left with
  | false =>
    change (rawAddBankValueF om base x y bank).realize (rawMem E) v ↔ _
    simpa using read
  | true =>
    change
      (((DeltaFormula.mem x base).and (DeltaFormula.equal x y)).bOr
        ((DeltaFormula.mem x base).neg.and (rawAddBankValueF om base x y bank))).realize (rawMem E) v ↔ _
    simp only [realize_bOr,DeltaFormula.realize,read,hX,hY,hBase,H.raw_num_mem_num_iff,eq]
    by_cases h : ix<n₀ <;> simp [h]

end DeltaFormula
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawDoubleNamedSlotStepF
