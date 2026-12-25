import IUGregoryActualRawDoubleNamedSlotStep

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

/-- The numeric meaning of a single verified row: an identity at a
left free slot, or a real addition certificate from that exact input
row's witness bank. -/
def RawDoubleNamedSlotEvidence (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ)
    (left : Bool) (base bank i j : ℕ) : Prop :=
  if left=true ∧ i<base then i=j else
    ∃ cert, RawRunValue (rawMem E) bank (nums i) cert ∧
      RawNatAddCertificate (rawMem E) (nums i) (nums base) (nums j) cert (nums 0) (nums 1) (nums 2)

def RawDoubleNamedSlotGraphRead (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ)
    (left : Bool) (base depth graph bank : ℕ) : Prop :=
  (∀ i : Fin (base+depth), ∃ j : Fin (base+base+depth),
    RawRunValue (rawMem E) graph (nums i) (nums j)) ∧
  ∀ row, rawMem E row graph →
    ∃ (i : Fin (base+depth)) (j : Fin (base+base+depth)),
      ModelsSetPair (rawMem E) row (nums i) (nums j) ∧
      RawDoubleNamedSlotEvidence E nums left base bank i.val j.val

/-- Same physical graph validator on either an actual finite ordinal
or the whole true omega object. The domain/range read, rather than a
second copy of the bounded program, controls this specialization. -/
def RawDoubleNamedSlotDomainRead (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ)
    (left : Bool) (base graph bank : ℕ) (P Q : ℕ→Prop) : Prop :=
  (∀ i, P i → ∃ j, Q j ∧ RawRunValue (rawMem E) graph (nums i) (nums j)) ∧
  ∀ row, rawMem E row graph → ∃ i j, P i ∧ Q j ∧
    ModelsSetPair (rawMem E) row (nums i) (nums j) ∧
    RawDoubleNamedSlotEvidence E nums left base bank i j

namespace DeltaFormula

/-- Actual full relation on physical old slot addresses, with no
junk rows, target bounded by its honest doubled width, and each
shifted row certified at that same input id. -/
def rawDoubleNamedSlotGraphF {n : ℕ} (left : Bool)
    (om base oldWidth newWidth graph bank : Fin n) : DeltaFormula n :=
  (bAll oldWidth (fun u x => bExists (u newWidth) (fun v y => rawRunValue (v (u graph)) (v x) y))).and
    (bAll graph (fun u row => bindActualPair row (fun v x y =>
      ((DeltaFormula.mem x (v (u oldWidth))).and (DeltaFormula.mem y (v (u newWidth)))).and
        (rawDoubleNamedSlotStepF left (v (u om)) (v (u base)) x y (v (u bank))))))

theorem realize_rawDoubleNamedSlotGraphF_domains {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ x y,(∀ u,rawMem E u x ↔ rawMem E u y)→x=y)
    {n : ℕ} (left : Bool) (om base oldWidth newWidth graph bank : Fin n) (v : Fin n→ℕ)
    (baseN : ℕ) (hOm : v om=omega) (hBase : v base=nums baseN) (P Q : ℕ→Prop)
    (oldRead : ∀ x, rawMem E x (v oldWidth) ↔ ∃ i, P i ∧ x=nums i)
    (newRead : ∀ x, rawMem E x (v newWidth) ↔ ∃ j, Q j ∧ x=nums j) :
    (rawDoubleNamedSlotGraphF left om base oldWidth newWidth graph bank).realize (rawMem E) v ↔
      RawDoubleNamedSlotDomainRead E nums left baseN (v graph) (v bank) P Q := by
  let R := rawMem E
  let read (u : Fin (n+1)→Fin (n+1+4)) (x y : Fin (n+1+4)) :=
    ((DeltaFormula.mem x (u oldWidth.castSucc)).and (DeltaFormula.mem y (u newWidth.castSucc))).and
      (rawDoubleNamedSlotStepF left (u om.castSucc) (u base.castSucc) x y (u bank.castSucc))
  let evidence (x y : ℕ) : Prop :=
    ∃ i j, P i ∧ Q j ∧ x=nums i ∧ y=nums j ∧ RawDoubleNamedSlotEvidence E nums left baseN (v bank) i j
  have rowSpec (row : ℕ) :
      (bindActualPair (Fin.last n) read).realize R (Fin.snoc v row) ↔
      ∃ x y,ModelsSetPair R row x y ∧ evidence x y := by
    simpa only [Fin.snoc_last] using
      realize_bindActualPair_of_exactRead R (Fin.last n) read (Fin.snoc v row) evidence (fun a x b y => by
        let t : Fin (n+1+4)→ℕ := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v row) a) x) b) y
        have ho : t om.castSucc.castSucc.castSucc.castSucc.castSucc=omega := by
          simpa only [t,Fin.snoc_castSucc] using hOm
        have hb : t base.castSucc.castSucc.castSucc.castSucc.castSucc=nums baseN := by
          simpa only [t,Fin.snoc_castSucc] using hBase
        let step := (rawDoubleNamedSlotStepF left om.castSucc.castSucc.castSucc.castSucc.castSucc
          base.castSucc.castSucc.castSucc.castSucc.castSucc
          (Fin.last (n+2)).castSucc.castSucc (Fin.last (n+4))
          bank.castSucc.castSucc.castSucc.castSucc.castSucc).realize R t
        have stepRead {i j : ℕ} (hx : x=nums i) (hy : y=nums j) :
            step ↔ RawDoubleNamedSlotEvidence E nums left baseN (v bank) i j := by
          have hx' : t (Fin.last (n+2)).castSucc.castSucc=nums i := by
            simpa only [t,Fin.snoc_castSucc,Fin.snoc_last] using hx
          have hy' : t (Fin.last (n+4))=nums j := by simpa only [t,Fin.snoc_last] using hy
          simpa only [step,RawDoubleNamedSlotEvidence,t,Fin.snoc_castSucc] using
            realize_rawDoubleNamedSlotStepF H ext left _ _ _ _ bank.castSucc.castSucc.castSucc.castSucc.castSucc t ho hb hx' hy'
        simp only [read,DeltaFormula.realize,Fin.snoc_castSucc,Fin.snoc_last]
        change ((R x (v oldWidth) ∧ R y (v newWidth)) ∧ step) ↔ evidence x y
        rw [show R x (v oldWidth) ↔ _ from oldRead x,show R y (v newWidth) ↔ _ from newRead y]
        constructor
        · rintro ⟨⟨hx,hy⟩,h⟩
          obtain ⟨i,hi,ei⟩ := hx
          obtain ⟨j,hj,ej⟩ := hy
          exact ⟨i,j,hi,hj,ei,ej,(stepRead ei ej).mp h⟩
        · rintro ⟨i,j,hi,hj,ei,ej,h⟩
          exact ⟨⟨⟨i,hi,ei⟩,⟨j,hj,ej⟩⟩,(stepRead ei ej).mpr h⟩)
  simp only [rawDoubleNamedSlotGraphF,DeltaFormula.realize,realize_bAll,realize_bExists,
    realize_rawRunValue,Fin.snoc_castSucc,Fin.snoc_last]
  change
    ((∀ x,R x (v oldWidth) → ∃ y,R y (v newWidth) ∧ RawRunValue R (v graph) x y) ∧
      ∀ row,R row (v graph) → (bindActualPair (Fin.last n) read).realize R (Fin.snoc v row)) ↔ _
  simp only [rowSpec]
  constructor
  · rintro ⟨total,rows⟩
    refine ⟨?_ ,?_⟩
    · intro i hi
      obtain ⟨y,hy,hit⟩ := total (nums i) ((oldRead _).mpr ⟨i,hi,rfl⟩)
      obtain ⟨j,hj,rfl⟩ := (newRead y).mp hy
      exact ⟨j,hj,hit⟩
    · intro row hr
      obtain ⟨x,y,hxy,i,j,hi,hj,rfl,rfl,h⟩ := rows row hr
      exact ⟨i,j,hi,hj,hxy,h⟩
  · rintro ⟨total,rows⟩
    refine ⟨?_ ,?_⟩
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := (oldRead x).mp hx
      obtain ⟨j,hj,hit⟩ := total i hi
      exact ⟨nums j,(newRead _).mpr ⟨j,hj,rfl⟩,hit⟩
    · intro row hr
      obtain ⟨i,j,hi,hj,hij,h⟩ := rows row hr
      exact ⟨nums i,nums j,hij,i,j,hi,hj,rfl,rfl,h⟩

theorem realize_rawDoubleNamedSlotGraphF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ x y,(∀ u,rawMem E u x ↔ rawMem E u y)→x=y)
    {n : ℕ} (left : Bool) (om base oldWidth newWidth graph bank : Fin n) (v : Fin n→ℕ)
    (baseN depth : ℕ) (hOm : v om=omega) (hBase : v base=nums baseN)
    (hOld : v oldWidth=nums (baseN+depth)) (hNew : v newWidth=nums (baseN+baseN+depth)) :
    (rawDoubleNamedSlotGraphF left om base oldWidth newWidth graph bank).realize (rawMem E) v ↔
      RawDoubleNamedSlotGraphRead E nums left baseN depth (v graph) (v bank) := by
  have oldRead (x : ℕ) : rawMem E x (v oldWidth) ↔ ∃ i, i<baseN+depth ∧ x=nums i := by
    rw [hOld,H.member_nat_iff]
  have newRead (x : ℕ) : rawMem E x (v newWidth) ↔ ∃ j, j<baseN+baseN+depth ∧ x=nums j := by
    rw [hNew,H.member_nat_iff]
  rw [realize_rawDoubleNamedSlotGraphF_domains H ext left om base oldWidth newWidth graph bank v
    baseN hOm hBase (fun i=>i<baseN+depth) (fun j=>j<baseN+baseN+depth) oldRead newRead]
  constructor
  · rintro ⟨total,rows⟩
    refine ⟨?_ ,?_⟩
    · intro i
      obtain ⟨j,hj,h⟩ := total i.val i.isLt
      exact ⟨⟨j,hj⟩,h⟩
    · intro row hrow
      obtain ⟨i,j,hi,hj,p,e⟩ := rows row hrow
      exact ⟨⟨i,hi⟩,⟨j,hj⟩,p,e⟩
  · rintro ⟨total,rows⟩
    refine ⟨?_ ,?_⟩
    · intro i hi
      obtain ⟨j,h⟩ := total ⟨i,hi⟩
      exact ⟨j.val,j.isLt,h⟩
    · intro row hrow
      obtain ⟨i,j,p,e⟩ := rows row hrow
      exact ⟨i.val,j.val,i.isLt,j.isLt,p,e⟩

end DeltaFormula

namespace OmegaStandard

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ} (H : OmegaStandard E nums omega)
include H

theorem rawDoubleNamedSlotGraph_modelsIndexGraph
    (ext : ∀ x y,(∀ u,rawMem E u x ↔ rawMem E u y)→x=y)
    {left : Bool} {base depth graph bank : ℕ}
    (ok : RawDoubleNamedSlotGraphRead E nums left base depth graph bank) :
    ModelsIndexGraph (rawMem E) (fun i : Fin (base+depth) => nums i)
      (fun i => nums (doubleNamedSlot left base depth i)) graph := by
  have readVal {i : Fin (base+depth)} {j : Fin (base+base+depth)}
      (r : RawDoubleNamedSlotEvidence E nums left base bank i.val j.val) :
      j=doubleNamedSlot left base depth i := by
    apply Fin.ext
    rw [doubleNamedSlot_val]
    by_cases h : left=true ∧ i.val<base
    · rw [ite_eq_left h]
      unfold RawDoubleNamedSlotEvidence at r
      rw [ite_eq_left h] at r
      exact r.symm
    · rw [ite_eq_right h]
      unfold RawDoubleNamedSlotEvidence at r
      rw [ite_eq_right h] at r
      obtain ⟨_,_,cert⟩ := r
      exact H.actual_rawNatAddCertificate_sound ext cert
  refine ⟨?_ ,?_⟩
  · intro i
    obtain ⟨j,row,hr,read⟩ := ok.1 i
    obtain ⟨i',j',p,r⟩ := ok.2 row hr
    have e := read.components_unique p
    have ei : i=i' := Fin.ext (H.nat_injective e.1)
    have ej : j=j' := Fin.ext (H.nat_injective e.2)
    subst i'
    subst j'
    have align := readVal r
    exact ⟨row,hr,by rw [align] at read; exact read⟩
  · intro row hr
    obtain ⟨i,j,read,r⟩ := ok.2 row hr
    have align := readVal r
    exact ⟨i,by rw [align] at read; exact read⟩

theorem actual_rawDoubleNamedSlotGraph_exists
    (ext : ∀ x y,(∀ u,rawMem E u x ↔ rawMem E u y)→x=y)
    (pair : ∀ x y,∃ q,ModelsSetPair (rawMem E) q x y)
    (ins : HasInternalInsert (rawMem E)) (left : Bool) (base depth : ℕ) :
    ∃ graph bank, RawDoubleNamedSlotGraphRead E nums left base depth graph bank := by
  classical
  let R := rawMem E
  have empty (x : ℕ) : ¬R x (nums 0) := fun h=>Bool.false_ne_true ((H.1 x).symm.trans h)
  have hex (i : Fin (base+depth)) :
      ∃ c, RawNatAddCertificate R (nums i) (nums base) (nums (i.val+base)) c (nums 0) (nums 1) (nums 2) :=
    H.actual_rawNatAddCertificate_exists ext pair ins i.val base
  let cert (i : Fin (base+depth)) := (hex i).choose
  have certSpec (i : Fin (base+depth)) := (hex i).choose_spec
  obtain ⟨bank,hBank⟩ := actual_finite_index_graph R (nums 0) empty ins pair
    (fun i : Fin (base+depth) => nums i) cert
  obtain ⟨graph,hGraph⟩ := actual_finite_index_graph R (nums 0) empty ins pair
    (fun i : Fin (base+depth) => nums i) (fun i => nums (doubleNamedSlot left base depth i))
  refine ⟨graph,bank,?_ ,?_⟩
  · intro i
    exact ⟨doubleNamedSlot left base depth i,hGraph.1 i⟩
  · intro row hr
    obtain ⟨i,read⟩ := hGraph.2 row hr
    refine ⟨i,doubleNamedSlot left base depth i,read,?_⟩
    unfold RawDoubleNamedSlotEvidence
    by_cases h : left=true ∧ i.val<base
    · rw [ite_eq_left h,doubleNamedSlot_val,ite_eq_left h]
    · rw [ite_eq_right h,doubleNamedSlot_val,ite_eq_right h]
      exact ⟨cert i,hBank.1 i,certSpec i⟩

theorem actual_rawDoubleNamedSlotGraph_bounded_exists
    (ext : ∀ x y,(∀ u,rawMem E u x ↔ rawMem E u y)→x=y)
    (pair : ∀ x y,∃ q,ModelsSetPair (rawMem E) q x y)
    (ins : HasInternalInsert (rawMem E)) (left : Bool) (base depth : ℕ) :
    ∃ graph bank, (DeltaFormula.rawDoubleNamedSlotGraphF left 0 1 2 3 4 5).realize (rawMem E)
      (![omega,nums base,nums (base+depth),nums (base+base+depth),graph,bank] : Fin 6→ℕ) ∧
    ModelsIndexGraph (rawMem E) (fun i : Fin (base+depth) => nums i)
      (fun i => nums (doubleNamedSlot left base depth i)) graph := by
  obtain ⟨graph,bank,read⟩ := H.actual_rawDoubleNamedSlotGraph_exists ext pair ins left base depth
  let v : Fin 6→ℕ := ![omega,nums base,nums (base+depth),nums (base+base+depth),graph,bank]
  exact ⟨graph,bank,(DeltaFormula.realize_rawDoubleNamedSlotGraphF H ext left 0 1 2 3 4 5
    v base depth rfl rfl rfl rfl).mpr read,H.rawDoubleNamedSlotGraph_modelsIndexGraph ext read⟩

end OmegaStandard
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawDoubleNamedSlotGraphF
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_rawDoubleNamedSlotGraph_bounded_exists
