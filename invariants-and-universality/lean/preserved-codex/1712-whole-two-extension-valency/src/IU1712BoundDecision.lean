import IU1712BoundSyntax
/-! All neighborhood bounds at once, with a single ground decision set for the entire index object. -/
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

variable {s : Slots I X} {f t : I → DeltaCount.Stage r → PosetRO P}
  {w : I → (DeltaCount.Stage r × DeltaCount.Stage r) → PosetRO P}

def Rules (f t : I → Vtx → Alg) (w : I → (Vtx × Vtx) → Alg) (b c : Alg) : Prop :=
  (∃ x, b = ⊤ ∧ c = ⨆ i, t x i) ∨
  (∃ x y z i, y ≠ z ∧ b = w x (y,i) ⊓ w x (z,i) ∧ c = ⊥) ∨
  (∃ x a y, b = t x a ⊓ f x y ∧ c = ⨆ i : {i // i < a}, w x (y,i.val))

theorem exSlot (s : Slots I X) (d : ZFSet.{u} → Prop) :
    (∃ x ∈ X, d x) ↔ ∃ i, d (s.key i) := by
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨i,rfl⟩ := s.onto _ hx
    exact ⟨i,h⟩
  · exact fun ⟨i,h⟩ => ⟨_,s.mem i,h⟩

theorem belowJoin (p : P) (a : Vtx) (u : Vtx → Alg) :
    condition p ≤ (⨆ i : {i // i < a}, u i.val)ᶜ ↔
      ∀ q ≤ p, ∀ i, i < a → ¬ condition q ≤ u i := by
  rw [avoidJoin]
  exact ⟨fun h q hq i hi => h q hq ⟨i,hi⟩,fun h q hq i => h q hq _ i.property⟩

theorem breakIff {D T W : ZFSet.{u}}
    (d : ∀ i j p, Cell S.M D (s.key i) (lab j) (pt p) ↔ condition p ≤ f i j)
    (u : ∀ i j p, Cell S.M T (s.key i) (lab j) (pt p) ↔ condition p ≤ t i j)
    (v : ∀ i y z p, Cell S.M W (s.key i) (pair (lab y) (lab z)) (pt p) ↔
      condition p ≤ w i (y,z)) (p : P) :
    Breaks S.M X Base pc S.code.orderCode D T W (pt p) ↔ Violates (Rules f t w) p := by
  simp only [Breaks,exSlot s,exOrd,allOrd,allP S,S.code.pair_iff,ne_eq,
    (listed_inj r.ord).eq_iff,d,u,v,listed_lt]
  constructor
  · rintro (⟨x,h⟩|⟨x,y,z,i,n,e,a⟩|⟨x,a,y,k,j,h⟩)
    · exact ⟨_,_,.inl ⟨x,rfl,rfl⟩,le_inf le_top (avoidJoin.mpr h)⟩
    · exact ⟨_,_,.inr (.inl ⟨x,y,z,i,n,rfl,rfl⟩),le_inf (le_inf e a) (by simp)⟩
    · exact ⟨_,_,.inr (.inr ⟨x,a,y,rfl,rfl⟩),le_inf (le_inf k j)
        ((belowJoin p a (fun i => w x (y,i))).mpr h)⟩
  rintro ⟨_,_,(⟨x,rfl,rfl⟩|⟨x,y,z,i,n,rfl,rfl⟩|⟨x,a,y,rfl,rfl⟩),e⟩
  · exact .inl ⟨x,avoidJoin.mp (e.trans inf_le_right)⟩
  · exact .inr (.inl ⟨x,y,z,i,n,le_inf_iff.mp (e.trans inf_le_left)⟩)
  · exact .inr (.inr ⟨x,a,y,e.trans (inf_le_left.trans inf_le_left),
      e.trans (inf_le_left.trans inf_le_right),
      (belowJoin p a (fun i => w x (y,i))).mp (e.trans inf_le_right)⟩)

include b in
theorem boundDecision (hx : X ∈ S.M) (hl : Base ∈ S.M)
    (d : Bits S s (ordSlots r.ord) f) (u : Bits S s (ordSlots r.ord) t)
    (v : Bits S s (duo (ordSlots r.ord) (ordSlots r.ord)) w) :
    S.groundSet (decisions (Rules f t w)) ∈ S.M := by
  have U := ground_space S.forcing b
  obtain ⟨D,hd,e⟩ := cells b hx hl d
  obtain ⟨T,ht,k⟩ := cells b hx hl u
  obtain ⟨W,hw,j⟩ := cells b hx (U.prod hl hl) v
  have args := (((((two ht hw).cons hd).cons S.order_mem).cons S.carrier_mem).cons hl).cons hx
  obtain ⟨R,hr,a⟩ := select U S.carrier_mem args (breaksTest U (parameter args 0)
    (parameter args 1) (parameter args 2) (parameter args 3) (parameter args 4)
    (parameter args 5) (parameter args 6) input)
  rw [decisionEq]
  apply denseCode b hr
  intro p
  exact (a _).trans ((and_iff_right (S.code.tag_mem p)).trans
    (breakIff (S := S) (s := s) (f := f) (t := t) (w := w) (W := W)
      e k (fun i y z => j i (y,z)) p))

end IU1712.Stock
end
