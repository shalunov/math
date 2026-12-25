import IUGregoryActualFreshAbsoluteGraph
import IUGregoryActualAtomicFixedLowerShift
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

def absoluteNamedIndex {n m : ℕ} (j : Fin n→Fin m) (i : ℕ) : ℕ :=
  if h : i<n then (j ⟨i,h⟩).val else m+(i-n)

/-- The named finite assignment replaces the displayed free slots;
the opened binder coordinates are moved by the fixed difference
of the two base widths. No injectivity of the named assignment
is required. -/
def namedArgumentSlots {n m : ℕ} (j : Fin n→Fin m) (d : ℕ)
    (i : Fin (n+d)) : Fin (m+d) :=
  ⟨absoluteNamedIndex j i.val,by
    by_cases h : i.val<n
    · simp only [absoluteNamedIndex,dif_pos h]
      have lt := (j ⟨i.val,h⟩).isLt
      omega
    · simp only [absoluteNamedIndex,dif_neg h]
      have lt := i.isLt
      omega⟩

theorem namedArgumentSlots_zero {n m : ℕ} (j : Fin n→Fin m) : namedArgumentSlots j 0=j := by
  funext i
  apply Fin.ext
  have h : i.val<n := i.isLt
  simp [namedArgumentSlots,absoluteNamedIndex,h]

theorem namedArgumentSlots_castSucc {n m : ℕ} (j : Fin n→Fin m) (d : ℕ)
    (i : Fin (n+d)) : namedArgumentSlots j (d+1) i.castSucc = (namedArgumentSlots j d i).castSucc := by
  apply Fin.ext
  rfl

theorem namedArgumentSlots_last {n m : ℕ} (j : Fin n→Fin m) (d : ℕ) :
    namedArgumentSlots j (d+1) (Fin.last (n+d)) = Fin.last (m+d) := by
  apply Fin.ext
  have h : ¬ n+d<n := by omega
  simp [namedArgumentSlots,absoluteNamedIndex,h]

theorem snoc_comp_namedArgumentSlots {D : Type u} {n m : ℕ} (j : Fin n→Fin m) (d : ℕ)
    (t : Fin (m+d)→D) (a : D) :
    Fin.snoc t a ∘ namedArgumentSlots j (d+1) =
      Fin.snoc (t ∘ namedArgumentSlots j d) a := by
  funext i
  refine Fin.lastCases ?_ (fun j'=>?_ ) i
  · simp only [Function.comp_apply, Fin.snoc_last]
    exact (congrArg (Fin.snoc t a : Fin (m+d+1)→D) (namedArgumentSlots_last j d)).trans (Fin.snoc_last _ _)
  · simp only [Function.comp_apply,namedArgumentSlots_castSucc,Fin.snoc_castSucc]

namespace DeltaFormula

/-- Finite bounded arithmetic for the two possible base-width
orders. The numeral output is required separately; the reverse
branch does not hypothesize a non-standard subtraction object. -/
def absoluteNamedTailF (n m : ℕ) {k : ℕ} (om old new : Fin k) : DeltaFormula k :=
  if n≤m then numeralShiftF (m-n) om old new else numeralShiftF (n-m) om new old

theorem realize_absoluteNamedTailF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (n m i k : ℕ) (hi : n≤i) :
    (absoluteNamedTailF n m 0 1 2).realize (rawMem E) ![omega,nums i,nums k] ↔
      k=m+(i-n) := by
  by_cases le : n≤m
  · rw [absoluteNamedTailF,if_pos le]
    have r := realize_numeralShiftF H ext (m-n) 0 1 2 ![omega,nums i,nums k] i rfl rfl
    exact r.trans (by change nums k = nums (i+(m-n)) ↔ _; rw [H.nat_injective.eq_iff]; omega)
  · rw [absoluteNamedTailF,if_neg le]
    have r := realize_numeralShiftF H ext (n-m) 0 2 1 ![omega,nums i,nums k] k rfl rfl
    exact r.trans (by change nums i = nums (k+(n-m)) ↔ _; rw [H.nat_injective.eq_iff]; omega)

/-- A fixed finite named row graph covers the first n slots.
Above that literal numeral bound, the actual checked arithmetic
implements the whole bound-slot map. -/
def rawAbsoluteNamedRowF (n m : ℕ) : DeltaFormula 5 :=
  bindActualPair 4 (fun up x out=>
    ((DeltaFormula.equal x (up 3)).and (.mem out (up 0))).and
      (((DeltaFormula.mem x (up 1)).and (rawRunValue (up 2) x out)).bOr
        (((DeltaFormula.mem x (up 1)).neg).and ((absoluteNamedTailF n m 0 1 2).relabelSlots ![up 0,x,out]))))

theorem realize_rawAbsoluteNamedRowF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    {n m : ℕ} (j : Fin n→Fin m) {finite : ℕ}
    (table : ModelsIndexGraph (rawMem E) (fun i : Fin n=>nums i) (fun i=>nums (j i)) finite)
    (i row : ℕ) :
    (rawAbsoluteNamedRowF n m).realize (rawMem E) ![omega,nums n,finite,nums i,row] ↔
      ModelsSetPair (rawMem E) row (nums i) (nums (absoluteNamedIndex j i)) := by
  let R := rawMem E
  have below : R (nums i) (nums n) ↔ i<n :=
    H.member_nat_iff.trans ⟨fun ⟨a,ha,eq⟩=>(H.nat_injective eq).symm ▸ ha,fun h=>⟨i,h,rfl⟩⟩
  let wish (x out : ℕ) : Prop := (x=nums i ∧ R out omega) ∧
    ((R x (nums n) ∧ RawRunValue R finite x out) ∨
      (¬R x (nums n) ∧ (absoluteNamedTailF n m 0 1 2).realize R ![omega,x,out]))
  have exposing :
      (rawAbsoluteNamedRowF n m).realize R ![omega,nums n,finite,nums i,row] ↔
        ∃ x out,ModelsSetPair R row x out ∧ wish x out := by
    unfold rawAbsoluteNamedRowF
    refine (realize_bindActualPair_of_exactRead R _ _ _ wish ?_).trans ?_
    · intro ss x rr out
      unfold wish
      simp only [DeltaFormula.realize,realize_bOr,realize_rawRunValue,realize_relabelSlots,
        Fin.snoc_castSucc,Fin.snoc_last]
      have e : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (![omega,nums n,finite,nums i,row] :
          Fin 5→ℕ) ss) x) rr) out ∘
            ![(0:Fin 5).castSucc.castSucc.castSucc.castSucc,
              (Fin.last 6).castSucc.castSucc,Fin.last 8] = ![omega,x,out] := by
        funext k
        fin_cases k <;> simp [Function.comp_apply]
      rw [e]; rfl
    · rfl
  have inOmega (a : ℕ) : R (nums a) omega := (H.2.2 _).mpr ⟨a,rfl⟩
  have inj : Injective (fun i : Fin n=>nums i) := fun a b e=>Fin.ext (H.nat_injective e)
  rw [exposing]
  constructor
  · rintro ⟨x,out,hPair,⟨rfl,hOut⟩,hBranch⟩
    obtain ⟨k,rfl⟩ := (H.2.2 _).mp hOut
    rcases hBranch with ⟨hIn,hVal⟩|⟨hNot,hTail⟩
    · have hi := below.mp hIn
      have h := (table.runValue_iff inj ⟨i,hi⟩ (nums k)).mp hVal
      have h' : ModelsSetPair R row (nums i) (nums (j ⟨i,hi⟩)) := h ▸ hPair
      simpa only [absoluteNamedIndex,dif_pos hi] using h'
    · have hi : n≤i := Nat.le_of_not_gt (fun hi=>hNot (below.mpr hi))
      have h := (realize_absoluteNamedTailF H ext n m i k hi).mp hTail
      simpa only [absoluteNamedIndex,dif_neg (Nat.not_lt_of_ge hi),← h] using hPair
  · intro h
    refine ⟨nums i,nums (absoluteNamedIndex j i),h,⟨rfl,inOmega _⟩,?_⟩
    by_cases hi : i<n
    · exact Or.inl ⟨below.mpr hi,(table.runValue_iff inj ⟨i,hi⟩ _).mpr
        (by simp only [absoluteNamedIndex,dif_pos hi])⟩
    · exact Or.inr ⟨fun v=>hi (below.mp v),(realize_absoluteNamedTailF H ext n m i _ (Nat.le_of_not_gt hi)).mpr
        (by simp only [absoluteNamedIndex,dif_neg hi])⟩

end DeltaFormula

/-- One real admissible graph of every argument, including free
repetitions and all potential nested bound variables. -/
theorem OmegaStandard.actual_absolute_named_graph
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega n m : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (ins : HasInternalInsert (rawMem E)) (j : Fin n→Fin m) :
    ∃ graph,ModelsIndexGraph (rawMem E) nums (fun i=>nums (absoluteNamedIndex j i)) graph := by
  let R := rawMem E
  have empty (a : ℕ) : ¬R a (nums 0) := fun h=>Bool.false_ne_true ((H.1 a).symm.trans h)
  obtain ⟨finite,table⟩ := actual_finite_index_graph R (nums 0) empty ins pair (fun i : Fin n=>nums i)
    (fun i=>nums (j i))
  let q := DeltaFormula.rawAbsoluteNamedRowF n m
  let p := (![omega,nums n,finite] : Fin 3→ℕ)
  have read (i row : ℕ) :
      q.realize R (Fin.append p ![nums i,row]) ↔ ModelsSetPair R row (nums i) (nums (absoluteNamedIndex j i)) := by
    have e : Fin.append p ![nums i,row] = ![omega,nums n,finite,nums i,row] := by
      funext k
      fin_cases k <;> rfl
    rw [e]
    exact DeltaFormula.realize_rawAbsoluteNamedRowF H ext j table i row
  have supply (x : ℕ) (hx : R x omega) : ∃ row,q.realize R (Fin.append p ![x,row]) := by
    obtain ⟨i,rfl⟩ := (H.2.2 x).mp hx
    obtain ⟨row,h⟩ := pair (nums i) (nums (absoluteNamedIndex j i))
    exact ⟨row,(read i row).mpr h⟩
  obtain ⟨graph,allRows,onlyRows⟩ := collects_strongly_bounded_tuple_of_collection_and_separation
    R coll sep 3 q p omega supply
  refine ⟨graph,?_ ,?_⟩
  · intro i
    obtain ⟨row,hr,hQ⟩ := allRows (nums i) ((H.2.2 _).mpr ⟨i,rfl⟩)
    exact ⟨row,hr,(read i row).mp hQ⟩
  · intro row hr
    obtain ⟨x,hx,hQ⟩ := onlyRows row hr
    obtain ⟨i,rfl⟩ := (H.2.2 x).mp hx
    exact ⟨i,(read i row).mp hQ⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.snoc_comp_namedArgumentSlots
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_absolute_named_graph
