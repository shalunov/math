import RR.Kernel
import IUYuStageTiles

open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open RR.Transport
namespace RR.Enum
noncomputable section
open scoped Classical
local notation "R" => ActualTotalRecursiveIn
variable {O : Set (ℕ →. ℕ)} {P Q : ℕ → Prop} {a b : ℕ → ℕ}

/-- A decidable witness, with the very same numerical oracle as in the book. -/
def Semi (O : Set (ℕ →. ℕ)) (P : ℕ → Prop) :=
  ∃ T : ℕ → ℕ → Prop, Check O (fun p => T p.unpair.1 p.unpair.2) ∧
    ∀ i, P i ↔ ∃ j, T i j

theorem semi_check (h : Check O P) : Semi O P :=
  ⟨fun i _ => P i,h.reindex .left,by simp⟩

theorem Semi.congr (h : Semi O P) (e : ∀ i, P i ↔ Q i) : Semi O Q :=
  (show P = Q from funext fun i => propext (e i)) ▸ h

theorem Semi.sub (h : Semi O P) (u : R O a) : Semi O (fun i => P (a i)) := by
  obtain ⟨T,d,e⟩ := h
  refine ⟨fun i j => T (a i) j,?_,fun i => e _⟩
  simpa only [Nat.unpair_pair,Function.comp_def] using
    d.reindex ((u.comp .left).pair .right)

theorem Semi.and (h : Semi O P) (k : Semi O Q) : Semi O (fun i => P i ∧ Q i) := by
  obtain ⟨T,d,e⟩ := h
  obtain ⟨U,f,g⟩ := k
  refine ⟨fun i j => T i j.unpair.1 ∧ U i j.unpair.2,?_,fun i => ?_⟩
  · simpa only [Nat.unpair_pair] using
      (d.reindex (.pair .left (projL .right))).and (f.reindex (.pair .left (projR .right)))
  simp only [e,g]
  exact ⟨fun ⟨⟨j,hj⟩,⟨l,hl⟩⟩ => ⟨Nat.pair j l,by simpa using And.intro hj hl⟩,
    fun ⟨_,ht,hu⟩ => ⟨⟨_,ht⟩,⟨_,hu⟩⟩⟩

theorem Semi.or (h : Semi O P) (k : Semi O Q) : Semi O (fun i => P i ∨ Q i) := by
  obtain ⟨T,d,e⟩ := h
  obtain ⟨U,f,g⟩ := k
  exact ⟨fun i j => T i j ∨ U i j,d.or f,fun i => by simp only [e,g,exists_or]⟩

theorem semi_ex {F : ℕ → ℕ → Prop} (h : Semi O (fun p => F p.unpair.1 p.unpair.2)) :
    Semi O (fun i => ∃ j, F i j) := by
  obtain ⟨T,d,e⟩ := h
  refine ⟨fun i j => T (Nat.pair i j.unpair.1) j.unpair.2,?_,fun i => ?_⟩
  · simpa only [Nat.unpair_pair] using
      d.reindex (.pair (.pair .left (projL .right)) (projR .right))
  have a (j : ℕ) : F i j ↔ ∃ t, T (Nat.pair i j) t := by simpa using e (Nat.pair i j)
  constructor
  · rintro ⟨j,u⟩
    obtain ⟨t,v⟩ := (a j).mp u
    exact ⟨Nat.pair j t,by simpa using v⟩
  exact fun ⟨_,v⟩ => ⟨_,(a _).mpr ⟨_,v⟩⟩

theorem semi_all {F : ℕ → ℕ → Prop} (ha : R O a)
    (h : Semi O (fun p => F p.unpair.1 p.unpair.2)) :
    Semi O (fun i => ∀ j < a i, F i j) := by
  obtain ⟨T,d,e⟩ := h
  let V (i j t : ℕ) := T (Nat.pair i j) t
  have f (i j : ℕ) : F i j ↔ ∃ t, V i j t := by simpa [V] using e (Nat.pair i j)
  refine ⟨fun i n => ∀ j < a i, ∃ t < n, V i j t,?_,fun i => ?_⟩
  · apply Check.all (ha.comp .left)
    apply Check.ex (projR .left)
    simpa only [Nat.unpair_pair,V] using d.reindex
      (.pair (.pair (projL (projL .left)) (projR .left)) .right)
  constructor
  · intro u
    have g (n : ℕ) (hn : n ≤ a i) : ∃ l, ∀ j < n, ∃ t < l, V i j t := by
      induction n with
      | zero => exact ⟨0, by simp⟩
      | succ n ih =>
        obtain ⟨l,hl⟩ := ih (by omega)
        obtain ⟨t,ht⟩ := (f i n).mp (u n hn)
        refine ⟨l+t+1,fun j hj => ?_⟩
        rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|lt
        · exact ⟨t,by omega,ht⟩
        obtain ⟨w,hw,bw⟩ := hl j lt
        exact ⟨w,by omega,bw⟩
    exact g _ le_rfl
  rintro ⟨n,u⟩ j hj
  obtain ⟨t,_,ht⟩ := u j hj
  exact (f i j).mpr ⟨t,ht⟩

def CE (O : Set (ℕ →. ℕ)) (X : ℕ → Record) :=
  Semi O (fun p => p.unpair.2 ∈ X p.unpair.1)

def Operator (F : Record → Record) :=
  (∀ k, Positive {X | k ∈ F X}) ∧
  ∀ (O : Set (ℕ →. ℕ)) (A : ℕ → Record), CE O A → CE O (fun n => F (A n))

def Reduces (X Y : Record) := ∃ F, Operator F ∧ F Y = X

theorem Operator.comp {F G : Record → Record} (f : Operator F) (g : Operator G) :
    Operator (fun x => F (G x)) := by
  refine ⟨fun k x hx => ?_,fun O A a => f.2 O _ (g.2 O A a)⟩
  obtain ⟨d,hd,hw⟩ := f.1 k _ hx
  obtain ⟨s,hs,ht⟩ := finite_witness (P:=fun i y => i ∈ G y) d g.1 x (fun _ hi => hd hi)
  exact ⟨s,hs,fun y hy => hw (G y) (fun _ hi => ht y hy _ hi)⟩

theorem Reduces.trans {X Y Z : Record} (h : Reduces X Y) (g : Reduces Y Z) :
    Reduces X Z := by
  obtain ⟨F,f,rfl⟩ := h
  obtain ⟨G,u,rfl⟩ := g
  exact ⟨_,f.comp u,rfl⟩

theorem Reduces.refl (X : Record) : Reduces X X :=
  ⟨id,⟨fun k _ h => ⟨{k},by simpa using h,fun _ g => g (by simp)⟩,fun _ _ h => h⟩,rfl⟩

def mask (d : ℕ) : Record := {i | d.testBit i = true}

/-- A numerical c.e. list of output/finite-requirement pairs. -/
def Listed (F : Record → Record) := ∃ T : ℕ → Prop, (∀ O, Semi O T) ∧
  ∀ X k, k ∈ F X ↔ ∃ d, T (Nat.pair d k) ∧ mask d ⊆ X

theorem mask_bound (d i : ℕ) (h : i ∈ mask d) : i < d := bit_bound h

theorem finite_mask (D : Finset ℕ) : ∃ d, mask d = (D : Set ℕ) := by
  let n := D.sup id + 1
  obtain ⟨d,hd,e⟩ := bit_cover (fun i => decide (i ∈ D)) n
  refine ⟨d,?_⟩
  ext i
  by_cases hi : i < n
  · simp [mask,e i hi]
  have hn : i ∉ D := fun h => hi (Nat.lt_succ_of_le (Finset.le_sup (f:=id) h))
  simp [mask,hn,Nat.testBit_lt_two_pow (hd.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hi)))]

theorem listed_iff (F : Record → Record) : Listed F ↔ Operator F := by
  constructor
  · rintro ⟨T,d,e⟩
    constructor
    · intro k X h
      obtain ⟨w,hw,hs⟩ := (e X k).mp h
      let B := (Finset.range w).filter (fun i => i ∈ mask w)
      have inc : mask w ⊆ (B : Set ℕ) := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (mask_bound _ _ hi),hi⟩
      exact ⟨B,fun _ hi => hs (Finset.mem_filter.mp hi).2,
        fun Y hy => (e Y k).mpr ⟨w,hw,inc.trans hy⟩⟩
    intro O A h
    unfold CE at *
    apply Semi.congr (P:=fun p => ∃ w, T (Nat.pair w p.unpair.2) ∧
      ∀ j < w, ¬ j ∈ mask w ∨ j ∈ A p.unpair.1)
    · apply semi_ex
      apply Semi.and ((d O).sub (.pair .right (projR .left)))
      apply semi_all .right
      apply Semi.or (semi_check (bit (projR .left) .right).not)
      simpa only [Nat.unpair_pair] using h.sub (.pair (projL (projL .left)) .right)
    intro p
    rw [e]
    refine exists_congr fun w => and_congr_right fun _ => ?_
    exact ⟨fun g i hi => (g i (mask_bound _ _ hi)).resolve_left (not_not.mpr hi),
      fun g i _ => or_iff_not_imp_left.mpr fun h => g (not_not.mp h)⟩
  intro h
  refine ⟨fun p => p.unpair.2 ∈ F (mask p.unpair.1),
    fun O => h.2 O mask (semi_check (bit .left .right)),fun X k => ?_⟩
  simp only [Nat.unpair_pair]
  constructor
  · intro hx
    obtain ⟨s,hs,hw⟩ := h.1 k _ hx
    obtain ⟨d,hd⟩ := finite_mask s
    exact ⟨d,hw _ (by rw [hd]),by rwa [hd]⟩
  exact fun ⟨_,a,b⟩ => (h.1 k).up b a

end
end RR.Enum
