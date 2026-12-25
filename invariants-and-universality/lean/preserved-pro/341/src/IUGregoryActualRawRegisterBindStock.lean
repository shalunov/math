import IUGregoryActualDeltaBindPairStock
import IUGregoryActualNumeralBind

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment.DeltaFormula

/-- Search a real certificate graph for the value at one specified
literal address, checking the actual numeral using only omega. -/
def rawRegisterValueF {n : ℕ} (address : ℕ) (omega graph value : Fin n) : DeltaFormula n :=
  bExists graph (fun a row=>bindActualPair row (fun b i x=>
    (isActualNumeralF address ((b ∘ a) omega) i).and (.equal x ((b ∘ a) value))))

theorem realize_rawRegisterValueF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
    (address : ℕ) {n : ℕ} (om graph value : Fin n) (t : Fin n→ℕ) (hOm : t om=omega) :
    (rawRegisterValueF address om graph value).realize (rawMem E) t ↔
      RawRunValue (rawMem E) (t graph) (nums address) (t value) := by
  let R := rawMem E
  unfold rawRegisterValueF RawRunValue
  rw [realize_bExists]
  refine exists_congr (fun row=>and_congr_right' ?_)
  refine (realize_bindActualPair_of_exactRead R _ _ _ (fun i x=>i=nums address ∧ x=t value) ?_).trans ?_
  · intro a i b x
    simp only [DeltaFormula.realize,Fin.snoc_castSucc,Fin.snoc_last,Function.comp_apply]
    refine and_congr_left' ?_
    have atOmega : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc t row) a) i) b) x : Fin (n+5) → ℕ)
        om.castSucc.castSucc.castSucc.castSucc.castSucc=omega := by
      simpa only [Fin.snoc_castSucc] using hOm
    simpa only [Fin.snoc_castSucc,Fin.snoc_last] using realize_isActualNumeralF H ext address
      om.castSucc.castSucc.castSucc.castSucc.castSucc (Fin.last (n+2)).castSucc.castSucc
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc t row) a) i) b) x) atOmega
  · simp only [Fin.snoc_last]
    constructor
    · rintro ⟨i,x,h,rfl,rfl⟩
      exact h
    · exact fun h=>⟨nums address,t value,h,rfl,rfl⟩

/-- A bounded register binder grows the Delta assignment by just
one real value. The witness set and graph are separately checked;
neither arbitrary unbounded choice nor graph functionality is
needed for soundness of a complete accepted register read. -/
def bindRawRegisterF {n : ℕ} (address : ℕ) (omega graph values : Fin n)
    (read : (Fin n→Fin (n+1))→Fin (n+1)→DeltaFormula (n+1)) : DeltaFormula n :=
  bExists values (fun up x=>(rawRegisterValueF address (up omega) (up graph) x).and (read up x))

theorem realize_bindRawRegisterF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
    (address : ℕ) {n : ℕ} (om graph values : Fin n)
    (read : (Fin n→Fin (n+1))→Fin (n+1)→DeltaFormula (n+1)) (t : Fin n→ℕ) (hOm : t om=omega) :
    (bindRawRegisterF address om graph values read).realize (rawMem E) t ↔
      ∃ x,rawMem E x (t values) ∧ RawRunValue (rawMem E) (t graph) (nums address) x ∧
        (read Fin.castSucc (Fin.last n)).realize (rawMem E) (Fin.snoc t x) := by
  simp only [bindRawRegisterF,realize_bExists,DeltaFormula.realize]
  refine exists_congr (fun x=>and_congr_right' (and_congr_left' ?_))
  simpa only [Fin.snoc_castSucc,Fin.snoc_last] using
    realize_rawRegisterValueF H ext address om.castSucc graph.castSucc (Fin.last n) (Fin.snoc t x)
      (by simpa only [Fin.snoc_castSucc] using hOm)

end InvariantsUniversality.GregoryFragment.DeltaFormula

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_bindRawRegisterF
