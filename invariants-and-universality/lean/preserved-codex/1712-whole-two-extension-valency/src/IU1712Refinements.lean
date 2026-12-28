import IU1712Matched
/-! Ground selection from a table of raw book outputs, on the exact preorder of the supplied stage. -/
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

def indices (S : Stage P) : Slots P S.code.carrier :=
  ⟨S.code.tag,S.code.inj,S.code.tag_mem,fun _ h => ZFSet.mem_range.mp h⟩

theorem groundEq {D : Set P} {T : ZFSet.{u}} (sub : T ⊆ pc)
    (read : ∀ p, pt p ∈ T ↔ p ∈ D) : S.groundSet D = T := by
  apply ZFSet.ext
  intro z
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp h
    exact (read _).mpr i.property
  · intro h
    obtain ⟨p,rfl⟩ := (indices S).onto _ (sub h)
    exact (S.mem_groundSet D p).mpr ((read p).mp h)

/-- A first-order presentation of the output labels of the original
book. Its parameters and the domain belong to the ground. -/
def Presented (S : Stage P) (q : P → P) : Prop :=
  ∃ v, Params S.M v ∧ ∃ d : ZFSet.{u} → ZFSet.{u} → Prop,
    Nonempty (Test (root S.M v).more.more (fun w => d w.2.1 w.1)) ∧
    ∀ i j, d (S.code.tag i) (S.code.tag j) ↔ q i = j

def GraphCode (S : Stage P) (q : P → P) : Prop :=
  ∃ D ∈ S.M, ∀ i j, pair (S.code.tag i) (S.code.tag j) ∈ D ↔ q i = j

include b in
theorem graphCode {q : P → P} (h : Presented S q) : GraphCode S q := by
  obtain ⟨v,hv,p,⟨test⟩,f⟩ := h
  have U := ground_space S.forcing b
  obtain ⟨D,hd,_,r⟩ := cutPairs U S.carrier_mem S.carrier_mem hv (d := p) test
  exact ⟨D,hd,fun i j => (r _ _).trans
    ((and_iff_right (S.code.tag_mem i)).trans ((and_iff_right (S.code.tag_mem j)).trans (f i j)))⟩

structure Selected (S : Stage P) (q : P → P) where
  source : P → P
  refines : ∀ p, q (source p) ≤ p
  relation : ZFSet.{u}
  inside : relation ∈ S.M
  reads : ∀ p t, pair (S.code.tag p) (S.code.tag t) ∈ relation ↔ source p = t
  range_mem : S.groundSet (Set.range fun p => q (source p)) ∈ S.M

include b ac in
theorem chooseRefinements {q : P → P} (sub : ∀ p, q p ≤ p)
    (h : GraphCode S q) : Nonempty (Selected S q) := by
  obtain ⟨D,hd,d⟩ := h
  have U := ground_space S.forcing b
  have hv := (two hd S.order_mem).cons S.carrier_mem
  obtain ⟨T,ht,_,t⟩ := cutPairs U S.carrier_mem S.carrier_mem hv
    (d := fun p i => ∃ z ∈ pc, pair i z ∈ D ∧ pair z p ∈ S.code.orderCode)
    (Test.someIn U (parameter hv 0).up.up
      ((Test.edge U Slot.new.up Slot.new (parameter hv 1).up.up.up).and
        (Test.edge U Slot.new Slot.new.up.up (parameter hv 2).up.up.up)))
  have rel (p i : P) : pair (pt p) (pt i) ∈ T ↔ q i ≤ p := by
    rw [t]
    constructor
    · rintro ⟨_,_,z,hz,iz,zp⟩
      obtain ⟨j,rfl⟩ := (indices S).onto _ hz
      rw [(d _ _).mp iz]
      exact (S.code.pair_iff _ _).mp zp
    · intro le
      exact ⟨S.code.tag_mem p,S.code.tag_mem i,_,S.code.tag_mem (q i),(d _ _).mpr rfl,
        (S.code.pair_iff _ _).mpr le⟩
  obtain ⟨F,hf,s,k,u⟩ := chooseRows U S.carrier_mem S.carrier_mem ht (ac _ S.carrier_mem)
  have one (p : P) := u _ (S.code.tag_mem p) ⟨_,S.code.tag_mem p,(rel _ _).mpr (sub p)⟩
  have existsPick (p : P) : ∃ j, pair (pt p) (pt j) ∈ F := by
    obtain ⟨z,hz,_⟩ := one p
    obtain ⟨j,rfl⟩ := (indices S).onto _ (pair_mem_prod.mp (s hz)).2
    exact ⟨_,hz⟩
  choose f hit using existsPick
  have read (p i : P) : pair (pt p) (pt i) ∈ F ↔ f p = i :=
    ⟨fun e => S.code.inj ((one p).unique (hit p) e),fun e => e ▸ hit p⟩
  refine ⟨f,fun p => (rel _ _).mp (k _ _ (hit p)),F,hf,read,?_⟩
  have v := (two hf hd).cons S.carrier_mem
  obtain ⟨R,hr,a⟩ := select U S.carrier_mem v
    (Test.someIn U (parameter v 0) (Test.someIn U (parameter v 0).up
      ((Test.edge U Slot.new.up Slot.new (parameter v 1).up.up).and
        (Test.edge U Slot.new input.up.up (parameter v 2).up.up))))
  suffices S.groundSet (Set.range fun p => q (f p)) = R by rwa [this]
  apply groundEq (fun _ h => ((a _).mp h).1)
  intro p
  rw [a]
  constructor
  · rintro ⟨_,x,hx,y,hy,xy,yp⟩
    obtain ⟨i,rfl⟩ := (indices S).onto _ hx
    obtain ⟨j,rfl⟩ := (indices S).onto _ hy
    exact ⟨i,(congrArg q ((read _ _).mp xy)).trans ((d _ _).mp yp)⟩
  · rintro ⟨i,rfl⟩
    exact ⟨S.code.tag_mem _,_,S.code.tag_mem i,_,S.code.tag_mem (f i),hit i,(d _ _).mpr rfl⟩

include g in
theorem Selected.meets {q : P → P} (s : Selected S q) :
    ∃ p, S.iso (q (s.source p)) ∈ G :=
  hitRange g _ s.refines s.range_mem

end IU1712.Stock
end
