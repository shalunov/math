import IU1712Finite
/-! Reading individual rows, including finite path lengths, at a genuine
filter. The extra ground sets needed for non-atomic decisions are explicit. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2200000
noncomputable section
universe u
namespace IU1712.Code
open IUActualGroundForcing MixedBV.Ground ZFSet
open Cardinal Order EastonGround EastonBV SparseSpectrum MixedBV
open scoped Classical
variable {P : Type u} [Preorder P] {S : Stage P} {G : Set S.forcing.Conditions}
  {r v : Cardinal.{u}} {m : Arrow} {l : Levels r}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage r
local notation "Mtx" => BooleanSimpleGraph B V
local notation "L" => ord r.ord
local notation "tag" => atOrd r.ord
local notation "N" => extension S.forcing G

def mode (l : Levels r) : Arrow → Internal.Mode r
  | .ordinary => .ordinary l
  | .valency => .valency l
  | .forest => .forest l

theorem atFamily (l : Levels r) (a : B) (m : Arrow) (J : Type u) :
    At l a m J ↔ Internal.HasFamily (mode l m) J a := by
  cases m with
  | ordinary => exact (Internal.ordinary_iff l).symm
  | valency => exact (Internal.valency_iff l).symm
  | forest => exact (Internal.forest_iff l).symm

theorem atMatrices (l : Levels r) (a : B) (m : Arrow) (J : Type u) :
    At l a m J ↔ Internal.DenseMatrices (mode l m) J a :=
  (atFamily l a m J).trans (Internal.family_iff.trans Internal.names_iff)

theorem atRelational (h : Side P r v) (l : Levels r) (a : B) (ha : a ≠ ⊥)
    (m : Arrow) (J : Type u) (W : Internal.Point P) :
    At l a m J ↔ ∃ F : Internal.Family r J (⊤ : B), Internal.Relational W (mode l m) F := by
  constructor
  · intro x
    have ht : (⊤ : B) ≠ ⊥ := fun e => ha (bot_unique (le_top.trans_eq e))
    obtain ⟨_,_,F,_,_,k⟩ := (atFamily l ⊤ m J).mp
      ((h.budgets l _ ht m J).mpr ((h.budgets l _ ha m J).mp x))
    exact ⟨F,Internal.relational_iff.mpr (k.realizes W.top)⟩
  · rintro ⟨F,k⟩
    obtain ⟨b,hb,e⟩ := (Internal.relational_iff.mp k).local_cover
    exact (h.budgets l _ ha m J).mpr
      ((h.budgets l _ hb m J).mp ((atFamily l b m J).mpr e))

variable (hG : Generic S.forcing G)

variable {ι : Type u}

/-- Only the indicated dense set must be in the ground. -/
def splitSet (a : ι → B) : Set P :=
  {p | condition p ≤ (⨆ i, a i)ᶜ ∨ ∃ i, condition p ≤ a i}

def Split (S : Stage P) (a : ι → B) : Prop := S.groundSet (splitSet a) ∈ S.M

theorem splitDense (a : ι → B) (p : P) : ∃ q ≤ p, q ∈ splitSet a := by
  obtain ⟨t,ht,h|h⟩ := IU1637.decide_below (⨆ i, a i) p
  · obtain ⟨q,hq,i,hi⟩ := condition_choose h
    exact ⟨q,hq.trans ht,.inr ⟨i,hi⟩⟩
  · exact ⟨t,ht,.inl h⟩

theorem pick {a : ι → B} (hs : Split S a) (ha : (S.generic hG).point.sees (⨆ i, a i)) :
    ∃ i, (S.generic hG).point.sees (a i) := by
  obtain ⟨p,hp,h|⟨i,h⟩⟩ := Stage.meets hG _ hs (splitDense a)
  · exact ((S.generic hG).point.proper ((S.generic hG).point.up (inf_compl_eq_bot.le) ((S.generic hG).point.meet ha ⟨p,hp,h⟩))).elim
  · exact ⟨i,p,hp,h⟩

def Trace (hG : Generic S.forcing G) (r : Cardinal.{u}) (f : (DeltaCount.Stage r) → (DeltaCount.Stage r) → B) (D : ZFSet.{u}) : Prop :=
  ∀ i j, ZFSet.pair (atOrd r.ord i) (atOrd r.ord j) ∈ D ↔ (S.generic hG).point.sees (f i j)

def rowsOf (r : Cardinal.{u}) (e : Name B) (i j : (DeltaCount.Stage r)) : B :=
  Name.mem (Name.pair (Name.check (ordLabel r.ord i)) (Name.check (ordLabel r.ord j))) e

theorem traceName (hM : ModelsGround S.M) (hl : L ∈ S.M)
    {D : ZFSet.{u}} {d : Name B} (hd : Stage.Represents hG d D) :
    Trace hG r (rowsOf r d) D :=
  fun i j => Stage.edge_iff hM hG
    (Stage.rep_check hM hG _ (S.down hl (listed _ i)))
    (Stage.rep_check hM hG _ (S.down hl (listed _ j))) hd

def traceSet (hG : Generic S.forcing G) (r : Cardinal.{u}) (f : (DeltaCount.Stage r) → (DeltaCount.Stage r) → B) : ZFSet.{u} :=
  ZFSet.range fun t : {ij : (DeltaCount.Stage r) × (DeltaCount.Stage r) // (S.generic hG).point.sees (f ij.1 ij.2)} =>
    ZFSet.pair (atOrd r.ord t.val.1) (atOrd r.ord t.val.2)

theorem traceSet_pair {f : V → V → B} {x y : ZFSet.{u}} :
    ZFSet.pair x y ∈ traceSet hG r f ↔ ∃ i j, tag i = x ∧ tag j = y ∧ (S.generic hG).point.sees (f i j) := by
  rw [traceSet,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨i,j⟩,h⟩,e⟩
    exact ⟨i,j,(ZFSet.pair_inj.mp e).1,(ZFSet.pair_inj.mp e).2,h⟩
  · rintro ⟨i,j,rfl,rfl,h⟩
    exact ⟨⟨(i,j),h⟩,rfl⟩

theorem traceSet_trace (f : V → V → B) : Trace hG r f (traceSet hG r f) := by
  intro x y
  rw [traceSet_pair]
  constructor
  · rintro ⟨i,j,hi,hj,h⟩
    obtain rfl := listed_inj _ hi
    obtain rfl := listed_inj _ hj
    exact h
  · exact fun h => ⟨x,y,rfl,rfl,h⟩

theorem traceSet_match {a : B} (ha : (S.generic hG).point.sees a) {f : V → V → B}
    (one : ∀ x y z, y ≠ z → a ⊓ f x y ⊓ f x z = ⊥)
    (inj : ∀ x z y, x ≠ z → a ⊓ f x y ⊓ f z y = ⊥) :
    Match N (traceSet hG r f) := by
  intro x _ y _ z _ w _ xy zw
  obtain ⟨i,j,rfl,rfl,h⟩ := (traceSet_pair hG).mp xy
  obtain ⟨k,t,rfl,rfl,g⟩ := (traceSet_pair hG).mp zw
  have pos := (S.generic hG).point.meet ((S.generic hG).point.meet ha h) g
  constructor
  · intro e
    obtain rfl := listed_inj _ e
    exact congrArg _ (show j = t from by
      by_contra ne
      exact (S.generic hG).point.proper ((S.generic hG).point.up (one _ _ _ ne).le pos))
  · intro e
    obtain rfl := listed_inj _ e
    exact congrArg _ (show i = k from by
      by_contra ne
      exact (S.generic hG).point.proper ((S.generic hG).point.up (inj _ _ _ ne).le pos))

def branches (A : Mtx) (k : ℕ) (x y : V) : Option V → B
  | none => Wood.nearBy A.bit k x y
  | some z => A.bit x z ⊓ Wood.nearBy A.bit k z y

theorem branches_join (A : Mtx) (k : ℕ) (x y : V) :
    (⨆ i, branches A k x y i) = Wood.nearBy A.bit (k+1) x y := by
  rw [Wood.nearBy]
  refine le_antisymm (iSup_le fun i => ?_) (sup_le (le_iSup (branches A k x y) none)
    (iSup_le fun z => le_iSup (branches A k x y) (some z)))
  cases i with
  | none => exact le_sup_left
  | some z => exact (le_iSup (fun z => A.bit x z ⊓ Wood.nearBy A.bit k z y) z).trans le_sup_right

def Paths (S : Stage P) (A : Mtx) : Prop :=
  ∀ n x y, Split S (branches A n x y)

/-- The Boolean recursion takes the first edge. The certificate descends
from the last vertex, so we start it at the second argument. -/
theorem readPaths (B₀ : FiniteFrame N) (hl : L ∈ N)
    {D : ZFSet.{u}} {A : Mtx} (d : Shape L D) (tr : Trace hG r A.bit D) (split : Paths S A)
    (k : ℕ) (x y : V) :
    (S.generic hG).point.sees (Wood.nearBy A.bit k x y) ↔ Near N D (tag y) k (tag x) := by
  induction k generalizing x with
  | zero =>
    rw [Wood.nearBy,Near]
    split
    · subst_vars
      exact iff_of_true (S.generic hG).point.top rfl
    · rename_i ne
      exact iff_of_false (S.generic hG).point.proper (fun e => ne (listed_inj _ e))
  | succ k ih =>
    rw [← branches_join,Near]
    constructor
    · intro h
      obtain ⟨_|z,t⟩ := pick hG (split k x y) h
      · exact .inl ((ih x).mp t)
      · have edge := (tr x z).mpr ((S.generic hG).point.up inf_le_left t)
        exact .inr ⟨_,B₀.down hl (listed _ z),(ih z).mp ((S.generic hG).point.up inf_le_right t),
          (d.2 _ (listed _ x) _ (listed _ z) edge).2⟩
    · rintro (h|⟨t,_,near,e⟩)
      · exact (S.generic hG).point.up (le_iSup (branches A k x y) none) ((ih x).mpr h)
      have ht := (ZFSet.pair_mem_prod.mp (ZFSet.mem_prod.mpr (d.1 _ e))).1
      obtain ⟨z,rfl⟩ := (Stage.ordinal_elements r.ord _).mp ht
      have edge := (tr x z).mp (d.2 _ (listed _ z) _ (listed _ x) e).2
      exact (S.generic hG).point.up (le_iSup (branches A k x y) (some z)) ((S.generic hG).point.meet edge ((ih z).mpr near))

end IU1712.Code
end
