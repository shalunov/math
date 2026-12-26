import HeadFairLists
import IU821Model

open IU823
open ZFSet (pair)
open Function
open scoped Classical
noncomputable section
namespace InternalRHead
variable {M : IU823.U} {Z : IU823.TransitiveZF M} {α β γ : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (actualDegree ActualDegrees)
open IU1082 (nat)
variable {I : Type} {A : SortM Z I} {T : Box Z α} {x y : α → ℕ}
open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
variable {S : Setoid (R M)} {hS : Internal Z S}

theorem asZF (Z : TransitiveZF M) : IU821Internal.ZFModel M where
  down := fun h t => Z.transitive t h
  base := Z.base
  infinity := Z.omega
  separation := by
    intro a ha v hv φ hφ
    obtain ⟨b,hb,e⟩ := Z.separation a ha v hv φ hφ
    exact ⟨b,hb,fun x _ => e x⟩
  replacement := by
    intro a ha v hv φ hφ ex
    obtain ⟨b,hb,e⟩ := Z.replacement a ha v hv φ hφ ex
    exact ⟨b,hb,fun y hy => (e y).trans (and_iff_right hy)⟩

theorem list_header {n : ℕ} (p : Fin n → ℕ) :
    IU821Internal.listCode (List.ofFn p) = hist p := by
  apply ZFSet.ext
  intro x
  rw [IU821Internal.listCode,hist,ZFSet.mem_range,ZFSet.mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    have hi : i.val < n := by simpa using i.isLt
    exact ⟨⟨i.val,hi⟩,by simp [List.get_eq_getElem]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨i.val,by simp⟩,by simp [List.get_eq_getElem]⟩

theorem all_headers (u : List ℕ) : ∃ w, prefixCode w = IU821Internal.listCode u := by
  let p : HistFn := fun i => if h : i < u.length then u.get ⟨i,h⟩ else 0
  refine ⟨tab u.length p,?_⟩
  rw [prefix_tab]
  have eq : (fun i : Fin u.length => p i.val) = u.get := by
    funext i
    exact dite_eq_left i.isLt
  rw [eq]
  rfl

def respondList (s : U) (w : List ℕ) :=
  least fun k => pair (IU821Internal.listCode w) (nat k) ∈ s

theorem respond_compat (s : U) {w : List ℕ} {n : ℕ}
    (e : prefixCode n = IU821Internal.listCode w) : respondList s w = respond s n := by
  unfold respondList
  rw [← e]
  rfl

theorem strategy_mem821 (Z : TransitiveZF M) {s : U} (hs : s ∈ M) :
    IU821Internal.strategyCode (respondList s) ∈ M := by
  have i : Num (N Z) id := V.self _
  have codes := i.header.pairing (Num.respond hs i).v
  have eq : IU821Internal.strategyCode (respondList s) =
      ZFSet.range (fun n => pair (prefixCode n) (nat (respond s n))) := by
    apply ZFSet.ext
    intro x
    rw [IU821Internal.strategyCode,ZFSet.mem_range,ZFSet.mem_range]
    constructor
    · rintro ⟨w,rfl⟩
      obtain ⟨n,en⟩ := all_headers w
      exact ⟨n,by rw [respond_compat s en,en]⟩
    · rintro ⟨n,rfl⟩
      let u := List.ofFn fun i : Fin (size n) => get n i.val
      have e : prefixCode n = IU821Internal.listCode u := (list_header _).symm
      exact ⟨u,by rw [respond_compat s e,e]⟩
  rw [eq]
  exact codes.image

/-- An IU823 strategy may be partial off its own parity. The graph
on all finite lists is obtained by the least reply, with default zero
off the graph. Agreement is only used at the moving player's turns. -/
theorem asAD (Z : TransitiveZF M) (ad : AD M) : IU821Internal.AD M := by
  intro W hm typed
  have go (i : Bool) (h : Wins M W i.toNat) :
      ∃ s, IU821Internal.strategyCode s ∈ M ∧
        ∀ p, IU821Internal.playIn M p → IU821Internal.follows s i p →
          (IU821Internal.playCode p ∈ W ↔ i = false) := by
    obtain ⟨s,hs,tot,win⟩ := h
    refine ⟨respondList s,strategy_mem821 Z hs,fun p hp hf => ?_⟩
    have he : i.toNat = 0 ↔ i = false := by cases i <;> decide
    refine (win p hp ?_).trans he
    intro n hn
    have e : 2*(n/2)+i.toNat = n := by omega
    have ht := hf (n/2)
    rw [e] at ht
    have eq : prefixCode (tab n p) = IU821Internal.listCode (IU821Internal.before p n) :=
      (prefix_tab p n).trans (list_header _).symm
    rw [respond_compat s eq] at ht
    have ex : ∃ k, Act s (tab n p) k := by
      unfold Act
      rw [prefix_tab]
      exact (tot n hn (fun j => p j.val)).exists
    have v := ((respond_eq.mp ht).resolve_right fun t => t.2 ex).1
    unfold Act at v
    rwa [prefix_tab] at v
  rcases ad W hm typed with k|k
  · exact ⟨false,go false k⟩
  · exact ⟨true,go true k⟩

end InternalRHead
