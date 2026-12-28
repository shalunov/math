import IU1712Violations
/-! The actual dense decision set for all ground names, derived from the graph coefficient tables. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2800000
noncomputable section
universe u
namespace IU1712.Stock
open IUActualGroundForcing MixedBV.Ground MixedBV.Ground.Relative ZFSet
open IU1712.Code IU1712.Join
open Cardinal Order EastonGround EastonBV SparseSpectrum MixedBV
open scoped Classical
variable {P : Type u} [Preorder P] {S : Stage P} {G : Set S.forcing.Conditions}
  {J I : Type u} {K L X Y : ZFSet.{u}} {r v : Cardinal.{u}} {l : Levels r} {m : Arrow}
local notation "Alg" => PosetRO P
local notation "Vtx" => DeltaCount.Stage r
local notation "Matrix" => BooleanSimpleGraph Alg Vtx
local notation "Base" => ord r.ord
local notation "lab" => atOrd r.ord
local notation "Ext" => extension S.forcing G
local notation "Raw" => Relative.Code S.forcing
local notation "pc" => S.code.carrier
local notation "pt" => S.code.tag
variable (b : GroundZF S.M) (ac : OrdinalChoice S.M) (g : Generic S.forcing G)

theorem exOrd (a : Ordinal.{u}) (d : ZFSet.{u} → Prop) :
    (∃ x ∈ ord a, d x) ↔ ∃ i, d (atOrd a i) := by
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨i,rfl⟩ := (ordSlots _).onto _ hx
    exact ⟨i,h⟩
  · exact fun ⟨i,h⟩ => ⟨_,listed _ i,h⟩

theorem allOrd (a : Ordinal.{u}) (d : ZFSet.{u} → Prop) :
    (∀ x ∈ ord a, d x) ↔ ∀ i, d (atOrd a i) := by
  constructor
  · exact fun h i => h _ (listed _ i)
  · intro h x hx
    obtain ⟨i,rfl⟩ := (ordSlots _).onto _ hx
    exact h i

theorem allP (S : Stage P) (d : ZFSet.{u} → Prop) :
    (∀ x ∈ S.code.carrier, d x) ↔ ∀ p, d (S.code.tag p) := by
  constructor
  · exact fun h p => h _ (S.code.tag_mem p)
  · intro h x hx
    obtain ⟨p,rfl⟩ := (indices S).onto _ hx
    exact h p

variable {A H : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage r)}
  {f : DeltaCount.Stage r → DeltaCount.Stage r → PosetRO P}
  {w : DeltaCount.Stage r → DeltaCount.Stage r → DeltaCount.Stage r → DeltaCount.Stage r → PosetRO P}
  {D T F W : ZFSet.{u}}

theorem failureIff (l : Levels r)
    (d : ∀ x y p, Cell S.M D (lab x) (lab y) (pt p) ↔ condition p ≤ A.bit x y)
    (t : ∀ x y p, Cell S.M T (lab x) (lab y) (pt p) ↔ condition p ≤ H.bit x y)
    (a : ∀ x y p, Cell S.M F (lab x) (lab y) (pt p) ↔ condition p ≤ f x y)
    (z : ∀ x y i j p, Cell S.M W (pair (lab x) (lab y)) (pair (lab i) (lab j)) (pt p)
      ↔ condition p ≤ w x y i j) (p : P) :
    Failures S.M Base pc S.code.orderCode D T F W (pt p) ↔
      Violates (Rule l .valency A H f w) p := by
  rw [deny]
  simp only [avoidJoin]
  simp only [Failures,Hole,Miss,exOrd,allOrd,allP S,S.code.pair_iff,ne_eq,
    (listed_inj r.ord).eq_iff,d,t,a,z,avoid,le_inf_iff]

include b in
theorem support (hl : Base ∈ S.M) (l : Levels r) (ha : Square S r A.bit)
    (hh : Square S r H.bit) : Supported S l .valency A H := by
  refine ⟨fun _ => ⟨pathCodes b hl ha,pathCodes b hl hh⟩,?_⟩
  intro e he c hc
  have U := ground_space S.forcing b
  obtain ⟨D,hd,d⟩ := cells b hl hl ha
  obtain ⟨T,ht,t⟩ := cells b hl hl hh
  obtain ⟨F,hf,f⟩ := cells b hl hl (actualRows b hl he)
  obtain ⟨W,hw,w⟩ := cells b (U.prod hl hl) (U.prod hl hl) (actualSquares b hl hc)
  have hv := (((((two hf hw).cons ht).cons hd).cons S.order_mem).cons S.carrier_mem).cons hl
  obtain ⟨R,hr,k⟩ := select U S.carrier_mem hv
    (failTest U (parameter hv 0) (parameter hv 1) (parameter hv 2) (parameter hv 3)
      (parameter hv 4) (parameter hv 5) (parameter hv 6) input)
  rw [decisionEq]
  apply denseCode b hr
  intro p
  exact (k _).trans ((and_iff_right (S.code.tag_mem p)).trans
    (failureIff (S := S) (A := A) (H := H) (f := rowsOf r (S.decode e))
      (w := squareRows (S.decode c)) (W := W) l d t f
        (fun x y i j => w (x,y) (i,j)) p))

end IU1712.Stock
end
