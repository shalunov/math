import IUOrthogonality
/-!
One transition with an arbitrary finite number of auxiliary covers.
One equivalence is set aside and the remaining ones are carried forward.
-/
noncomputable section
open scoped Classical
open SimpleGraph GH Finset MedianCore
namespace IUMedian
universe u
variable {X : Type u} {G : SimpleGraph X}
open Weiss MeasureTheory
open scoped ENat
variable [MeasurableSpace X]
variable [StandardBorelSpace X]

variable {D r k : ℕ} {H : SimpleGraph X}

def BoundedChange (G H : SimpleGraph X) :=
  ∀ t : ℕ, ∃ s : ℕ, ∀ x y, Near G t x y → Near H s x y

namespace CountSplits

theorem together_m (B : BG G) {U : Fin D → Set X} (m : ∀ i, MeasurableSet (U i))
    (r : ℕ) : BorelRel (together G r U) := by
  refine borel_all fun i => Borel.or (Borel.and ?_ ?_) (B.chains _ (m i))
  · exact Borel.not ((m i).preimage measurable_fst)
  · exact Borel.not ((m i).preimage measurable_snd)

theorem pad_m (B : BG G) {R : X → X → Prop} (mr : BorelRel R)
    (bd : ∀ x y, R x y → Near G r x y) {U : Set X} (m : MeasurableSet U) :
    MeasurableSet (pad R U) :=
  Quant.ex B.quant measurable_id (P:=fun x y => R x y ∧ y ∈ U)
    (fun _ _ h => near_reach (bd _ _ h.1)) (Borel.and mr (m.preimage measurable_snd))

structure Stage (G : SimpleGraph X) (k : ℕ) where
  r : ℕ
  pos : 1 ≤ r
  T : Fin (k+1) → X → X → Prop
  eqv : ∀ i, Equivalence (T i)
  m : ∀ i, BorelRel (T i)
  bound : ∀ i, ∃ b, ∀ x y, T i x y → Near G b x y

namespace Stage
omit [StandardBorelSpace X]
variable (S : Stage G k)
def out := S.T 0
def tail (i : Fin k) := S.T i.succ
def count (x y : X) := (splits S.T x y).card

theorem out_finite (B : BG G) : FiniteBorel S.out := by
  obtain ⟨b,h⟩ := S.bound 0
  exact ⟨S.eqv _,S.m _,fun x => (B.finite_ball b x).subset (fun y => h x y)⟩

theorem inside {x y : X} (e : S.out x y) : G.Reachable x y := by
  obtain ⟨_,h⟩ := S.bound 0
  exact near_reach (h _ _ e)

theorem charge (x y : X) :
    (splits S.tail x y).card ≤ S.count x y ∧
    (¬ S.out x y → (splits S.tail x y).card < S.count x y) := by
  let Q := (splits S.tail x y).image Fin.succ
  have q : Q.card = (splits S.tail x y).card := card_image_of_injective _ (Fin.succ_injective _)
  have s : Q ⊆ splits S.T x y := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  unfold count
  rw [← q]
  refine ⟨card_le_card s,fun hn => card_lt_card ⟨s,?_⟩⟩
  intro v
  have ht := v (show (0 : Fin (k+1)) ∈ splits S.T x y from mem_filter.mpr ⟨mem_univ _,hn⟩)
  obtain ⟨i,_,e⟩ := mem_image.mp ht
  exact Fin.succ_ne_zero i e

end Stage

theorem build (B : BG G) (a : BAsdimLE G D) (r : ℕ) (hr : 1 ≤ r)
    (R : Fin (D+1) → X → X → Prop)
    (e : ∀ i, Equivalence (R i)) (m : ∀ i, BorelRel (R i))
    (bd : ∀ i x y, R i x y → Near G r x y) (k : ℕ) :
    ∃ S : Stage G k, S.r = r ∧
      ∀ x y, Near G r x y → S.count x y ≤ (splits R x y).card := by
  let := B.lf
  obtain ⟨U,mu,cu,sep,bu⟩ := Recurrent.covers B.adj (a.cover B) hr
  let V (j : Fin (k+1)) (i : Fin (D+1)) := pad (R i) (U i j.val)
  have cv (j : Fin (k+1)) (x : X) : ∃ i, x ∈ V j i := by
    obtain ⟨i,hi⟩ := cu j.val x
    exact ⟨i,x,(e i).refl _,hi⟩
  have bound (j : Fin (k+1)) (i : Fin (D+1)) : ∃ b, Bound G r (V j i) b := by
    obtain ⟨b,hb⟩ := bu i j.val
    have s : V j i ⊆ thick G r (U i j.val) :=
      fun x ⟨y,l,t⟩ => ⟨y,t,bd i _ _ l⟩
    exact ⟨r+b+r,fun _ _ t => thick_bound hb (by omega) (t.mono s le_rfl)⟩
  let S : Stage G k :=
    ⟨r,hr,after G r R U,fun j => equiv (V j),
      fun j => together_m B (U:=V j) (fun i => pad_m B (m i) (bd i) (mu _ _)) r,
      fun j => bounded (cv j) (bound j)⟩
  exact ⟨S,rfl,fun _ _ l => cost e bd sep l (k+1)⟩

theorem first (B : BG G) (a : BAsdimLE G D) (k : ℕ) : Nonempty (Stage G k) := by
  obtain ⟨S,_⟩ := build B a 1 le_rfl (fun _ => Eq) (fun _ => ⟨Eq.refl,Eq.symm,Eq.trans⟩)
    (fun _ => borel_equal) (fun _ x _ e => e ▸ near_self _ _ x) k
  exact ⟨S⟩

def Transition (S : Stage G (D+1)) (T : Stage H k) :=
  ∀ x y, Near G S.r x y → Near H T.r x y ∧ T.count x y ≤ (splits S.tail x y).card

theorem transition (B : BG H) (a : BAsdimLE H D) (ch : BoundedChange G H)
    (S : Stage G (D+1)) (k : ℕ) : ∃ T : Stage H k, Transition S T := by
  choose b hb using S.bound
  let t := S.r + univ.sup b
  obtain ⟨c,hc⟩ := ch t
  have bd (i : Fin (D+1)) (x y) (h : S.tail i x y) : Near H (c+1) x y := by
    have l : b i.succ ≤ t :=
      (le_sup (f:=b) (mem_univ i.succ)).trans (Nat.le_add_left _ _)
    exact near_mono (hc x y (near_mono (hb _ _ _ h) l)) (Nat.le_succ _)
  obtain ⟨T,ht,hq⟩ := build B a _ (Nat.succ_pos c) S.tail
    (fun i => S.eqv i.succ) (fun i => S.m i.succ) bd k
  refine ⟨T,?_⟩
  intro x y h
  have e := near_mono (hc _ _ (near_mono h (Nat.le_add_right _ _))) (Nat.le_succ c)
  exact ⟨ht.symm ▸ e,hq x y e⟩

end CountSplits
end IUMedian
