import IU1712Graphs
/-! The same two products as IU1712.matched_products. Exact graph
sentences under the stated code production conditions and a separate
unconditional obstruction to using the external cardinal labels. -/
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

open IUActualGroundForcing.Membership

def Least (m : Arrow) (U O X K : ZFSet.{u}) : Prop :=
  RosterCovers m U O X K ∧ ∀ j ∈ K, ¬ RosterCovers m U O X j

def minimumFormula (m : Arrow) : Formula :=
  both (Lang.roster m (bound 2) (bound 1) (bound 0))
    (Ab (bound 0) fun j => negation (Lang.roster m (bound 2) (bound 1) j)) 3

set_option maxRecDepth 8000 in
theorem minimumScope (m : Arrow) : (minimumFormula m).Scoped 3 := by cases m <;> rfl

set_option maxRecDepth 8000 in
theorem minimumEval (m : Arrow) (U O X K : ZFSet.{u}) :
    (minimumFormula m).eval U [O,X,K] ↔ Least m U O X K := by cases m <;> rfl

variable (hG : Generic S.forcing G)

theorem minimumNames (hM : ModelsGround S.M) (m : Arrow) (o y k : Stage.Domain hG) :
    Stage.sat hG [o,y,k] (minimumFormula m) ↔
      Least m N (Stage.read hG o) (Stage.read hG y) (Stage.read hG k) :=
  (atFilter hM hG [o,y,k] _ (minimumScope m)).trans (minimumEval m _ _ _ _)

/-- Only budgets at or below the candidate price are used. -/
def Supply (l : Levels r) (m : Arrow) (v : Cardinal.{u}) : Prop :=
  ord (price v m).ord ∈ N ∧
    Resources hG l m v (ordSlots (price v m).ord) ∧
      ∀ a < (price v m).ord, a ≠ 0 → Resources hG l m v (ordSlots a)

theorem minimumOfSupply (hM : ModelsGround S.M) (ho : omega ∈ N) (hl : L ∈ S.M)
    (stock : Supply hG l m v) : Least m N omega L (ord (price v m).ord) := by
  refine ⟨(budget hG hM ho hl stock.2.1).mpr (mk_ord_toType _).ge,?_⟩
  intro j hj hit
  obtain ⟨i,rfl⟩ := (Stage.ordinal_elements _ _).mp hj
  have lt := i.toOrd.property
  have fr := finiteFrame hM hG ho
  have nonzero : i.toOrd.val ≠ 0 := by
    intro zero
    obtain ⟨_,_,_,serve⟩ := hit
    have empty : Legal m N omega L L ∅ := by
      by_cases h : ∃ x, x ∈ L
      · exact emptyLegal m fr.empty h
      refine ⟨⟨fun _ e => (notMem_empty _ e).elim,fun _ _ _ _ e => (notMem_empty _ e).elim⟩,
        fun x hx => (h ⟨x,hx⟩).elim,?_⟩
      cases m
      · rfl
      · rfl
      · change Leaves _ _ _ _
        rintro X _ sub _ ⟨x,hx,_⟩
        exact (h ⟨x,sub _ hx⟩).elim
    obtain ⟨j,hj,_⟩ := serve _ fr.empty empty
    obtain ⟨t,_⟩ := (Stage.ordinal_elements i.toOrd.val j).mp hj
    exact (not_lt_of_ge (show 0 ≤ t.toOrd.val from bot_le)) (t.toOrd.property.trans_eq zero)
  have enough := (budget hG hM ho hl (stock.2.2 i.toOrd.val lt nonzero)).mp hit
  rw [mk_toType] at enough
  exact (Cardinal.lt_ord.mp lt).not_ge enough

theorem sentenceOfSupply (hM : ModelsGround S.M) (ho : omega ∈ N) (hl : L ∈ S.M)
    (stock : Supply hG l m v) :
    (minimumFormula m).Realize N [omega,L,ord (price v m).ord] ∧
      ∃ o y k : Stage.Domain hG, Stage.read hG o = omega ∧ Stage.read hG y = L ∧
        Stage.read hG k = ord (price v m).ord ∧ Stage.sat hG [o,y,k] (minimumFormula m) := by
  have hL := ground_subset_extension S.forcing (hM.checkFragment S.forcing) hG hl
  have ans := minimumOfSupply hG hM ho hl stock
  have ok : Valid N [omega,L,ord (price v m).ord] :=
    extend (extend (extend (by simp [Valid]) stock.1) hL) ho
  refine ⟨(interpret (extensionFrame hM hG) _ ok _ (minimumScope m)).mpr
    ((minimumEval m _ _ _ _).mpr ans),?_⟩
  obtain ⟨o,eo⟩ := Stage.read_surj hM hG ho
  obtain ⟨y,ey⟩ := Stage.read_surj hM hG hL
  obtain ⟨k,ek⟩ := Stage.read_surj hM hG stock.1
  refine ⟨o,y,k,eo,ey,ek,(minimumNames hG hM m o y k).mpr ?_⟩
  rwa [eo,ey,ek]

def Values (U : ZFSet.{u}) (r v : Cardinal.{u}) : Prop :=
  (minimumFormula .ordinary).Realize U [omega,ord r.ord,ord (1 : Cardinal.{u}).ord] ∧
  (minimumFormula .forest).Realize U [omega,ord r.ord,ord (1 : Cardinal.{u}).ord] ∧
  (minimumFormula .valency).Realize U [omega,ord r.ord,ord v.ord]

def Interpretation (r v : Cardinal.{u}) : Prop :=
  Actual S hG ∧
    (omega ∈ N → ord r.ord ∈ S.M →
      ∀ l : Levels r,
        (∀ (m : Arrow) (J : Type u) (K : ZFSet.{u}) (s : Slots J K), K ∈ N →
          Resources hG l m v s → ∀ c : B, c ≠ ⊥ →
          (At l c m J ↔ RosterCovers m N omega (ord r.ord) K) ∧
          (At l c m J ↔ (Lang.sentence m).Realize N [omega,ord r.ord,K])) ∧
        ((∀ m, Supply hG l m v) → Values N r v))

theorem interpretSide (side : Side P r v) (hM : ModelsGround S.M) : Interpretation hG r v := by
  refine ⟨actual S hM hG,?_⟩
  intro ho hl l
  constructor
  · intro m J K s hk data c hc
    have e := at_iff_internal hG side hM ho hl data hc
    have hL := ground_subset_extension S.forcing (hM.checkFragment S.forcing) hG hl
    exact ⟨e,e.trans (Lang.realizes m (extensionFrame hM hG) ho hL hk).symm⟩
  · intro supply
    exact ⟨(sentenceOfSupply hG hM ho hl (supply .ordinary)).1,
      (sentenceOfSupply hG hM ho hl (supply .forest)).1,
      (sentenceOfSupply hG hM ho hl (supply .valency)).1⟩

/-- Neither a generic point nor the internal arithmetic is assumed to
exist. The final two clauses hold for every supplied genuine filter
on the indicated full product and exhibit the ambient-label gap. -/
def OnGround {r : Cardinal.{u}} (A : GroundScale r 0) (d : ∀ i, Factor (A.ν i))
    (v : Cardinal.{u}) : Prop :=
  ∀ (U : ZFSet.{u}) (h : Contains (ProductOrder d) U), ModelsGround U →
    ∀ (g : Set (stage h).forcing.Conditions) (hg : Generic (stage h).forcing g),
      Interpretation hg r v ∧ ∀ i, Gap (ProductOrder d) (stage h) hg (A.ν i)

theorem products_with_adapter
    (gch : ∀ t : Cardinal.{u}, ℵ₀ ≤ t → (2 : Cardinal) ^ t = succ t)
    (hr : r.IsSingular) (α : Ordinal.{u}) (e : ℵ_ α = r) (small : α.card + ℵ₀ < r) :
    ∃ A : GroundScale r 0, ∃ d₀ d₁ : ∀ i, Factor (A.ν i),
      OnSites A ∅ gch d₀ ∧ OnSites A Set.univ gch d₁ ∧
      (∀ t, ℵ₀ ≤ t → Signed (ProductOrder d₀) t (continuum A t) ∧
        Signed (ProductOrder d₁) t (continuum A t)) ∧
      CofinalFailure r (ProductOrder d₀) (ProductOrder d₁) ∧
      Side (ProductOrder d₀) r 1 ∧ Side (ProductOrder d₁) r (succ r) ∧
      (∀ l : Levels r,
        (∃ Y : Name (PosetRO (ProductOrder d₀)), ValReceiver l Y) ∧
        NamedValLower (ProductOrder d₁) l) ∧
      OnGround A d₀ 1 ∧ OnGround A d₁ (succ r) := by
  obtain ⟨A,d₀,d₁,s₀,s₁,agree,failure,left,right,guests⟩ :=
    matched_products gch hr α e small
  exact ⟨A,d₀,d₁,s₀,s₁,agree,failure,left,right,guests,
    fun _ h hM _ hg => ⟨interpretSide hg left hM,product_gap hr s₀ h hM hg⟩,
    fun _ h hM _ hg => ⟨interpretSide hg right hM,product_gap hr s₁ h hM hg⟩⟩


/-- On the stopped side, a single obstruction budget suffices when
smaller ordinal budgets admit internal injections into the roster.
No external choice of a bijection is used to relabel the internal set. -/
theorem stoppedMinimum (hM : ModelsGround S.M) (ho : omega ∈ N) (hl : L ∈ S.M)
    (large : ord (succ r).ord ∈ N) (images : Images N)
    (small : ∀ j ∈ ord (succ r).ord, Into N j L)
    (high : Resources hG l .valency (succ r) (ordSlots (succ r).ord))
    (low : Resources hG l .valency (succ r) (ordSlots r.ord)) :
    (minimumFormula .valency).Realize N [omega,L,ord (succ r).ord] := by
  have fr := extensionFrame hM hG
  have hL := ground_subset_extension S.forcing (hM.checkFragment S.forcing) hG hl
  have ok : Valid N [omega,L,ord (succ r).ord] :=
    extend (extend (extend (by simp [Valid]) large) hL) ho
  rw [interpret fr _ ok _ (minimumScope .valency),minimumEval]
  refine ⟨(budget hG hM ho hl high).mpr (mk_ord_toType _).ge,?_⟩
  intro j hj cover
  have hit := recode fr images (fr.down large hj) hL (small _ hj) cover
  have b : succ r ≤ #r.ord.ToType := (budget hG hM ho hl low).mp hit
  exact (lt_succ r).not_ge (b.trans_eq (mk_ord_toType r))

/-- A lone host only has to beat the empty budget. -/
theorem oneMinimum (hM : ModelsGround S.M) (ho : omega ∈ N) (hl : L ∈ S.M)
    (one : price v m = 1) (inN : ord (1 : Cardinal.{u}).ord ∈ N)
    (stock : Resources hG l m v (ordSlots (1 : Cardinal.{u}).ord)) :
    (minimumFormula m).Realize N [omega,L,ord (1 : Cardinal.{u}).ord] := by
  have supply : Supply hG l m v := by
    unfold Supply
    rw [one]
    refine ⟨inN,stock,?_⟩
    intro a ha ne
    have hc : a.card < 1 := Cardinal.lt_ord.mp ha
    have e : a.card = 0 := Cardinal.lt_one_iff.mp hc
    exact (ne (Ordinal.card_eq_zero.mp e)).elim
  rw [← one]
  exact (sentenceOfSupply hG hM ho hl supply).1

end IU1712.Code
end
