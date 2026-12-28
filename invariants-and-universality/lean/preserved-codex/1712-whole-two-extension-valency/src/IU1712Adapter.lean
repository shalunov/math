import IU1712Choices
/-! One adapter for every budget, in both syntax systems, on the same supplied genuine filter. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2700000
noncomputable section
universe u
namespace IU1712.Join
open IUActualGroundForcing MixedBV.Ground MixedBV.Ground.Relative ZFSet
open IU1712.Code
variable {N L X Y Z D H K I E F T x y z a : ZFSet.{u}} {m : Arrow}
open Cardinal Order EastonGround EastonBV SparseSpectrum MixedBV
open scoped Classical
variable {P : Type u} [Preorder P] {S : Stage P} {G : Set S.forcing.Conditions}
  {r v : Cardinal.{u}} {l : Levels r}
local notation "Alg" => PosetRO P
local notation "Vtx" => DeltaCount.Stage r
local notation "Matrix" => BooleanSimpleGraph Alg Vtx
local notation "Base" => ord r.ord
local notation "Big" => ord (Cardinal.ord (succ r))
local notation "Ext" => extension S.forcing G
local notation "Raw" => Relative.Code S.forcing

variable (b : GroundZF S.M) (g : Generic S.forcing G)

theorem legacyLeast (fr : Code.Frame N) (s : Spectrum N r v m) :
    Least m N omega Base (ord (price v m).ord) := by
  refine ⟨(s.comparison _ s.inside).mpr ((s.labels _ s.inside (ordSlots _)).mpr
    (mk_ord_toType _).ge),?_⟩
  intro j hj h
  obtain ⟨i,rfl⟩ := (Stage.ordinal_elements _ _).mp hj
  have h' := fr.down s.inside hj
  have e := (s.labels _ h' (ordSlots i.toOrd.val)).mp ((s.comparison _ h').mp h)
  rw [mk_toType] at e
  exact (Cardinal.lt_ord.mp i.toOrd.property).not_ge e

def ReadMinimum (m : Arrow) (X T : ZFSet.{u}) : Prop :=
  Relative.Minimum Ext (kind m) X T ∧
  (minimumFormula m).Realize Ext [omega,X,T] ∧
  ∀ x t : Raw, x.get G = X → t.get G = T →
    CodedMinimum b G (kind m) x t ∧
    Local g (atNames g b (readCodes x t t)) (minCode (ground_space S.forcing b) (kind m)) ∧
    ∃ p ∈ G, Force S.forcing p (Relative.Code.args x t)
      (minCode (ground_space S.forcing b) (kind m))

theorem readMinimum (ac : OrdinalChoice S.M) (ho : omega ∈ Ext) (hl : Base ∈ S.M)
    (s : Spectrum Ext r v m) : ReadMinimum b g m Base (ord (price v m).ord) := by
  have fr := finiteFrame b.basic g ho
  have hL := ground_subset_extension S.forcing (b.basic.checkFragment S.forcing) g hl
  obtain ⟨_,bank,k⟩ := listedPower b g ac ((ground_space S.forcing b).prod hl hl)
  have a := minimum (generic_space b g) fr hL s.inside bank k s.comparison
  have ok : Valid Ext [omega,Base,ord (price v m).ord] :=
    extend (extend (extend (by simp [Valid]) s.inside) hL) ho
  refine ⟨a,(interpret fr.toFrame _ ok _ (minimumScope m)).mpr
    ((minimumEval m _ _ _ _).mpr (legacyLeast fr.toFrame s)),?_⟩
  rintro x t ex et
  have h : Relative.Minimum Ext (kind m) (x.get G) (t.get G) := by rwa [ex,et]
  have q := minimum_matches g b x t (kind m)
  exact ⟨(coded_minimum b g (kind m) x t).mp h,q.1.mpr h,q.2.mp h⟩

/-- One choice of Boolean plan data suffices for every level schedule
and every nonzero coefficient, by the original Side.budgets. -/
structure Adapter (r v : Cardinal.{u}) (m : Arrow) : Prop where
  native : Spectrum Ext r v m
  arbitrary : ∀ I ∈ Ext, PublicCover m Ext (ord r.ord) I ↔ Code.RosterCovers m Ext omega (ord r.ord) I
  named : ∀ x i : Raw, x.get G = ord r.ord →
    (Named b G m x i ↔ Code.RosterCovers m Ext omega (ord r.ord) (i.get G))
  at_iff : ∀ (l : Levels r) (c : Alg), c ≠ ⊥ → ∀ I ∈ Ext, ∀ (J : Type u), Slots J I →
    (IU1712.At l c m J ↔ Code.RosterCovers m Ext omega (ord r.ord) I) ∧
    (IU1712.At l c m J ↔ PublicCover m Ext (ord r.ord) I) ∧
    (IU1712.At l c m J ↔ (Lang.sentence m).Realize Ext [omega,ord r.ord,I])
  ordinal : ∀ (l : Levels r) (a : Ordinal.{u}) (x : Name Alg),
    Stage.Represents g x (ord a) → ord a ∈ S.M →
      ((S.generic g).point.sees (ordinalBudget l m x) ↔ PublicCover m Ext (ord r.ord) (ord a))
  least : ReadMinimum b g m (ord r.ord) (ord (price v m).ord)

theorem adapter (side : Side P r v) (hr : 1 < r) (ac : OrdinalChoice S.M)
    (ho : omega ∈ Ext) (hl : Base ∈ S.M) (data : Data g l m v) :
    Adapter b g r v m := by
  have s := spectrum b g hr ac ho hl data
  have fr := finiteFrame b.basic g ho
  have inc := ground_subset_extension S.forcing (b.basic.checkFragment S.forcing) g
  have fam := fun I hI => genericFamilies b g ac fr m hl (I := I) hI
  refine ⟨s,fam,?_,?_,?_,readMinimum b g ac ho hl s⟩
  · intro x i eq
    rw [namedIff b g,eq]
    exact fam _ (i.mem G)
  · intro l' c hc I hi J slots
    have e := (side.budgets l' c hc m J).trans
      (((s.comparison I hi).trans (s.labels I hi slots)).symm)
    exact ⟨e,e.trans (fam I hi).symm,
      e.trans (Lang.realizes m fr.toFrame ho (inc hl) hi).symm⟩
  · intro l' a x hx ha
    exact (readOrdinal g side b.basic hx ha l' m).trans
      (((fam _ (inc ha)).trans ((s.comparison _ (inc ha)).trans
        (s.labels _ (inc ha) (ordSlots a)))).symm)

end IU1712.Join
end
