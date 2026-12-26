import IU821Words

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Chapter4.Eggleston InvariantsUniversality.Chapter8.LocalSelection
open Context
variable {M : Z}

def wordCode (w : Word) := listCode (w.map Bool.toNat)
def binary : Z := ZFSet.range wordCode

theorem bitWord_inj : Function.Injective wordCode := by
  intro u v h
  have e := list_injective h
  exact (List.map_injective_iff.mpr (show Function.Injective Bool.toNat from by
    intro a b; cases a <;> cases b <;> simp)) e

theorem opens_entry {B : ℕ → Basis} {i : ℕ} {w : Word} :
    pair (nat i) (wordCode w) ∈ opensCode B ↔ B i w := by
  constructor
  · intro h
    obtain ⟨⟨⟨j,u⟩,hj⟩,eq⟩ := mem_range.mp h
    change pair (nat j) (wordCode u) = pair (nat i) (wordCode w) at eq
    obtain ⟨e,r⟩ := pair_injective eq
    obtain rfl := nat_injective e
    obtain rfl := bitWord_inj r
    exact hj
  · exact fun h => mem_range.mpr ⟨⟨(i,w),h⟩,rfl⟩

def BinaryWord (w : Z) : Prop :=
  ∀ i ∈ numbers, ∀ b ∈ numbers, pair i b ∈ w → b ∈ nat 2

theorem binary_mem (z : ZFModel M) : binary ∈ M := by
  have hm : ZFSet.sep BinaryWord (histories M) ∈ M := by
    let v := [numbers,nat 2]
    apply z.separate (histories_mem z) v (by simp [v,z.infinity,z.nat_mem])
    let C := root M v
    have N := param (v:=v) z.infinity 0 (by simp [v]) rfl
    have two := param (v:=v) (z.nat_mem 2) 1 (by simp [v]) rfl
    unfold BinaryWord
    apply ball z N.lift
    apply ball z N.lift.lift
    exact ((C.more.here.lift.opair C.more.more.here z).mem C.here.lift.lift).imp
      (C.more.more.here.mem two.lift.lift.lift)
  convert hm using 1
  apply ZFSet.ext
  intro t
  rw [binary,mem_range,mem_sep]
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨list_history z _,fun i hi b hb h => ?_⟩
    obtain ⟨i,rfl⟩ := mem_range.mp hi
    obtain ⟨a,rfl⟩ := mem_range.mp hb
    obtain ⟨l,e⟩ := digit_mem.mp h
    rw [List.getElem_map] at e
    rw [← e,nat_nat]
    have il : i < w.length := by simpa using l
    cases w[i] <;> decide
  · rintro ⟨ht,h⟩
    obtain ⟨u,rfl⟩ := histories_words _ ht
    refine ⟨u.map (fun n => n == 1),?_⟩
    unfold wordCode
    apply congrArg listCode
    rw [List.map_map]
    apply List.ext_getElem (by simp)
    intro i _ hi
    have l := nat_nat.mp (h _ (nat_mem_numbers i) _ (nat_mem_numbers u[i])
      (digit_mem.mpr ⟨hi,rfl⟩))
    simp only [List.getElem_map,Function.comp_apply]
    rcases show u[i] = 0 ∨ u[i] = 1 by omega with e|e <;> rw [e] <;> rfl

theorem word_domain (w : Word) (k : ℕ) : DomainAt (wordCode w) (nat k) ↔ k = w.length := by
  let p := fun i : ℕ => ((w[i]?).getD false).toNat
  have e : w.map Bool.toNat = before p w.length := by
    apply List.ext_getElem
    · simp [before]
    · intro j h _
      have l : j < w.length := by simpa using h
      simp [before,p]
  rw [wordCode,e,domain_before]

theorem prefix_code (x : Tape) (n : ℕ) :
    wordCode (tapePrefix x n) = listCode (before (fun i => (x i).toNat) n) := by
  unfold wordCode
  apply congrArg listCode
  simp [tapePrefix,before,List.map_ofFn,Function.comp_def]

def Escape (M B j k w : Z) := DomainAt w k ∧ ∀ u ∈ M, pair j u ∈ B → ¬ u ⊆ w

def escapeOpen (M : Z) (B : ℕ → Basis) (j k : ℕ) : Basis :=
  fun w => Escape M (opensCode B) (nat j) (nat k) (wordCode w)

theorem escape_open_iff (z : ZFModel M) (B : ℕ → Basis) (j : ℕ) (x : Tape) :
    (∀ k ≥ j, x ∈ basicOpen (escapeOpen M B j k)) ↔ x ∉ basicOpen (B j) := by
  constructor
  · rintro h ⟨w,b,c⟩
    obtain ⟨v,⟨l,r⟩,d⟩ := h (max w.length j) (le_max_right _ _)
    have m := (word_domain v _).mp l
    apply r _ (listCode_mem z (w.map Bool.toNat)) (opens_entry.mpr b)
    change tapePrefix x w.length = w at c
    change tapePrefix x v.length = v at d
    change wordCode w ⊆ wordCode v
    rw [← c,← d,prefix_code,prefix_code]
    exact before_mono ((le_max_left _ _).trans_eq m)
  · intro h k _
    refine ⟨tapePrefix x k,⟨(word_domain _ _).mpr (by simp [tapePrefix]),?_⟩,
      prefix_self_in_rawCylinder _ _⟩
    intro u hu e sub
    apply h
    apply (openAt_iff z B j x).mp
    refine ⟨u,hu,e,?_⟩
    have r := (matches_iff _ _).mpr (prefix_self_in_rawCylinder x k)
    exact fun i hi b hb a => r i hi b hb (sub a)

theorem escapeFormula (z : ZFModel M) {C : Context M} {B J K W : C.Space → Z}
    (b : C.Reads B) (j : C.Reads J) (k : C.Reads K) (w : C.Reads W)
    (N : C.Reads (fun _ => numbers)) :
    C.Expresses (fun a => Escape M (B a) (J a) (K a) (W a)) := by
  unfold Escape DomainAt
  apply Expresses.conj
  · apply ball z N
    apply Expresses.iff (C.here.mem k.lift)
    apply bex z N.lift
    exact (C.here.lift.opair C.more.here z).mem w.lift.lift
  · apply allIn
    exact ((j.lift.opair C.here z).mem b.lift).imp (C.here.subset w.lift z).neg

end IU821Internal

