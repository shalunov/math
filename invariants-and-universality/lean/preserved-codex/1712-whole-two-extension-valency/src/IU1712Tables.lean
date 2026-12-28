import IU1712Incidence
/-! Sections and actual hereditary names for a ground-coded matrix. -/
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

def Bits (S : Stage P) (s : Slots I X) (t : Slots J Y) (f : I → J → Alg) : Prop :=
  Incidence S (duo s t) (fun z => f z.1 z.2)

def Cell (U D x y p : ZFSet.{u}) : Prop :=
  ∃ z ∈ U, z = pair x y ∧ pair z p ∈ D

variable {M : ZFSet.{u}} {A : Type (u+1)} {c : Env M A}
def cellTest (U : Space M) {d x y p : A → ZFSet.{u}} (hd : Slot c d)
    (hx : Slot c x) (hy : Slot c y) (hp : Slot c p) :
    Test c (fun w => Cell M (d w) (x w) (y w) (p w)) :=
  Test.ex ((Test.pairIs U hx.up hy.up Slot.new).and
    (Test.edge U Slot.new hp.up hd.up))

variable {s : Slots I X} {t : Slots J Y} {f : I → J → PosetRO P}

theorem cellIff (U : Space M) {D x y p : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) :
    Cell M D x y p ↔ pair (pair x y) p ∈ D := by
  constructor
  · rintro ⟨_,_,rfl,h⟩
    exact h
  · exact fun h => ⟨_,U.pairing hx hy,rfl,h⟩

include b in
theorem cells (hx : X ∈ S.M) (hy : Y ∈ S.M) (h : Bits S s t f) :
    ∃ D ∈ S.M, ∀ i j p, Cell S.M D (s.key i) (t.key j) (pt p) ↔ condition p ≤ f i j := by
  obtain ⟨D,hd,r⟩ := h
  exact ⟨D,hd,fun i j p => (cellIff (ground_space S.forcing b)
    (S.down hx (s.mem i)) (S.down hy (t.mem j))).trans (r (i,j) p)⟩

include b in
theorem row (hx : X ∈ S.M) (hy : Y ∈ S.M) (h : Bits S s t f) (i : I) :
    Incidence S t (f i) := by
  obtain ⟨D,hd,d⟩ := cells b hx hy h
  have hv := two hd (S.down hx (s.mem i))
  have U := ground_space S.forcing b
  obtain ⟨R,hr,_,r⟩ := cutPairs U hy S.carrier_mem hv (d := Cell S.M D (s.key i))
    (cellTest U (parameter hv 0).up.up (parameter hv 1).up.up Slot.new.up Slot.new)
  refine ⟨R,hr,fun j p => ?_⟩
  rw [r,and_iff_right (t.mem j),and_iff_right (S.code.tag_mem p),d]

include b in
theorem col (hx : X ∈ S.M) (hy : Y ∈ S.M) (h : Bits S s t f) (j : J) :
    Incidence S s (fun i => f i j) := by
  obtain ⟨D,hd,d⟩ := cells b hx hy h
  have hv := two hd (S.down hy (t.mem j))
  have U := ground_space S.forcing b
  obtain ⟨R,hr,_,r⟩ := cutPairs U hx S.carrier_mem hv (d := fun i p => Cell S.M D i (t.key j) p)
    (cellTest U (parameter hv 0).up.up Slot.new.up (parameter hv 1).up.up Slot.new)
  refine ⟨R,hr,fun i p => ?_⟩
  rw [r,and_iff_right (s.mem i),and_iff_right (S.code.tag_mem p),d]

include b g in
theorem readBits (hx : X ∈ S.M) (hy : Y ∈ S.M) (h : Bits S s t f) :
    ∃ D ∈ Ext, D ⊆ prod X Y ∧ ∀ i j,
      pair (s.key i) (t.key j) ∈ D ↔ (S.generic g).point.sees (f i j) := by
  obtain ⟨D,hd,u,k⟩ := readIncidence b g ((ground_space S.forcing b).prod hx hy) h
  exact ⟨D,hd,u,fun i j => k (i,j)⟩

def Square (S : Stage P) (r : Cardinal.{u}) (f : DeltaCount.Stage r → DeltaCount.Stage r → Alg) : Prop :=
  Bits S (ordSlots r.ord) (ordSlots r.ord) f

include b in
theorem traceMem (hl : Base ∈ S.M) {f : Vtx → Vtx → Alg} (h : Square S r f) :
    traceSet g r f ∈ Ext := by
  obtain ⟨D,hd,u,k⟩ := readBits b g hl hl h
  have eq : traceSet g r f = D := by
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨⟨⟨i,j⟩,v⟩,rfl⟩ := ZFSet.mem_range.mp hz
      exact (k i j).mpr v
    · intro hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp (u hz)
      obtain ⟨i,rfl⟩ := (ordSlots _).onto _ hx
      obtain ⟨j,rfl⟩ := (ordSlots _).onto _ hy
      exact (traceSet_trace g _ i j).mpr ((k _ _).mp hz)
  rwa [eq]

include b in
theorem traceNameExists (hl : Base ∈ S.M) {f : Vtx → Vtx → Alg} (h : Square S r f) :
    ∃ n : Raw, n.get G = traceSet g r f := code_exists (traceMem b g hl h)

end IU1712.Stock
end
