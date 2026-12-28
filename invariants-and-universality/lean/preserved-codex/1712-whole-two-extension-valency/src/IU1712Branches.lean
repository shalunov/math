import IU1712Ports
/-! A bounded formula for one path-extension step and its regular-open closure. -/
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

variable {Z N D H : ZFSet.{u}} {A : Type (u+1)} {c : Env N A}

def Branch (N L D H x y p : ZFSet.{u}) : Prop :=
  Cell N H x y p ∨ ∃ z ∈ L, Cell N D x z p ∧ Cell N H z y p

def branchTest (U : Space N) {l d h x y p : A → ZFSet.{u}} (hl : Slot c l)
    (hd : Slot c d) (hh : Slot c h) (hx : Slot c x) (hy : Slot c y) (hp : Slot c p) :
    Test c (fun w => Branch N (l w) (d w) (h w) (x w) (y w) (p w)) :=
  (cellTest U hh hx hy hp).or (Test.someIn U hl
    ((cellTest U hd.up hx.up Slot.new hp.up).and (cellTest U hh.up Slot.new hy.up hp.up)))

variable {F : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage r)}

theorem branchIff (k : ℕ)
    (d : ∀ i j p, Cell S.M D (lab i) (lab j) (pt p) ↔ condition p ≤ F.bit i j)
    (h : ∀ i j p, Cell S.M H (lab i) (lab j) (pt p) ↔ condition p ≤ Wood.nearBy F.bit k i j)
    (i j : Vtx) (p : P) :
    Branch S.M Base D H (lab i) (lab j) (pt p) ↔ ∃ z, condition p ≤ branches F k i j z := by
  constructor
  · rintro (e|⟨z,hz,a,e⟩)
    · exact ⟨none,(h _ _ _).mp e⟩
    · obtain ⟨w,rfl⟩ := (ordSlots _).onto _ hz
      exact ⟨some w,le_inf ((d _ _ _).mp a) ((h _ _ _).mp e)⟩
  · rintro ⟨(_|z),e⟩
    · exact .inl ((h _ _ _).mpr e)
    · exact .inr ⟨_,listed _ z,(d _ _ _).mpr (e.trans inf_le_left),
        (h _ _ _).mpr (e.trans inf_le_right)⟩

include b in
theorem stepRelation (hl : Base ∈ S.M) (k : ℕ) (base : Square S r F.bit)
    (prev : Square S r (Wood.nearBy F.bit k)) :
    ∃ R ∈ S.M, ∀ i j p, pair (pair (lab i) (lab j)) (pt p) ∈ R ↔
      ∃ z, condition p ≤ branches F k i j z := by
  obtain ⟨D,hd,d⟩ := cells b hl hl base
  obtain ⟨H,hh,h⟩ := cells b hl hl prev
  have hv := (two hd hh).cons hl
  have U := ground_space S.forcing b
  obtain ⟨R,hr,_,e⟩ := cutPairs U (U.prod hl hl) S.carrier_mem hv
    (d := fun a p => ∃ x ∈ Base, ∃ y ∈ Base, a = pair x y ∧ Branch S.M Base D H x y p)
    (Test.someIn U (parameter hv 0).up.up (Test.someIn U (parameter hv 0).up.up.up
      ((Test.pairIs U Slot.new.up Slot.new Slot.new.up.up.up).and
        (branchTest U (parameter hv 0).up.up.up.up (parameter hv 1).up.up.up.up
          (parameter hv 2).up.up.up.up Slot.new.up Slot.new Slot.new.up.up))))
  refine ⟨R,hr,?_⟩
  intro i j p
  rw [e,← branchIff k d h i j p]
  constructor
  · rintro ⟨_,_,_,_,_,_,eq,t⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    exact t
  · exact fun t => ⟨pair_mem_prod.mpr ⟨listed _ i,listed _ j⟩,S.code.tag_mem p,
      _,listed _ i,_,listed _ j,rfl,t⟩

include b in
theorem regular (hx : X ∈ S.M) {s : Slots I X} {a : I → J → Alg}
    (hd : D ∈ S.M) (d : ∀ i p, pair (s.key i) (pt p) ∈ D ↔ ∃ j, condition p ≤ a i j) :
    Incidence S s (fun i => ⨆ j, a i j) := by
  have hv := (two hd S.order_mem).cons S.carrier_mem
  have U := ground_space S.forcing b
  obtain ⟨R,hr,_,e⟩ := cutPairs U hx S.carrier_mem hv
    (d := fun x p => ∀ q ∈ pc, pair q p ∈ S.code.orderCode →
      ∃ t ∈ pc, pair t q ∈ S.code.orderCode ∧ pair x t ∈ D)
    (Test.every U (parameter hv 0).up.up
      ((Test.edge U Slot.new Slot.new.up (parameter hv 2).up.up.up).imp
        (Test.someIn U (parameter hv 0).up.up.up
          ((Test.edge U Slot.new Slot.new.up (parameter hv 2).up.up.up.up).and
            (Test.edge U Slot.new.up.up.up Slot.new (parameter hv 1).up.up.up.up)))))
  refine ⟨R,hr,fun i p => ?_⟩
  rw [e,and_iff_right (s.mem i),and_iff_right (S.code.tag_mem p)]
  constructor
  · intro h
    apply Stage.dense_le
    intro q hq
    obtain ⟨z,hz,zq,k⟩ := h _ (S.code.tag_mem q) ((S.code.pair_iff q p).mpr hq)
    obtain ⟨t,rfl⟩ := (indices S).onto _ hz
    obtain ⟨j,l⟩ := (d i t).mp k
    exact ⟨t,(S.code.pair_iff _ _).mp zq,l.trans (le_iSup _ j)⟩
  · intro h z hz zp
    obtain ⟨q,rfl⟩ := (indices S).onto _ hz
    have l := (S.code.pair_iff _ _).mp zp
    obtain ⟨t,ht,j,k⟩ := condition_choose ((condition_mono l).trans h)
    exact ⟨_,S.code.tag_mem t,(S.code.pair_iff _ _).mpr ht,(d _ _).mpr ⟨j,k⟩⟩

include b in
theorem nearBits (hl : Base ∈ S.M) (base : Square S r F.bit) (k : ℕ) :
    Square S r (Wood.nearBy F.bit k) := by
  have U := ground_space S.forcing b
  induction k with
  | zero =>
    have hv : Params S.M (fun _ => Base) := fun _ => hl
    obtain ⟨R,hr,_,e⟩ := cutPairs U (U.prod hl hl) S.carrier_mem hv
      (d := fun a _ => ∃ x ∈ Base, a = pair x x)
      (Test.someIn U (parameter hv 0).up.up (Test.pairIs U Slot.new Slot.new Slot.new.up.up))
    refine ⟨R,hr,?_⟩
    rintro ⟨i,j⟩ p
    change pair (pair (lab i) (lab j)) (pt p) ∈ R ↔ condition p ≤ Wood.nearBy F.bit 0 i j
    rw [e,Wood.nearBy]
    split
    · subst j
      exact iff_of_true ⟨pair_mem_prod.mpr ⟨listed _ i,listed _ i⟩,S.code.tag_mem p,
        _,listed _ i,rfl⟩ le_top
    · rename_i ne
      refine iff_of_false ?_ (fun e => IU1637.condition_nonzero p (bot_unique e))
      rintro ⟨_,_,x,_,t⟩
      obtain ⟨a,h⟩ := pair_inj.mp t
      exact ne (listed_inj _ (a.trans h.symm))
  | succ k ih =>
    obtain ⟨D,hd,d⟩ := stepRelation b hl k base ih
    have a := regular b (U.prod hl hl) (s := duo (ordSlots r.ord) (ordSlots r.ord))
      (a := fun z => branches F k z.1 z.2) hd (fun z => d z.1 z.2)
    simp only [branches_join] at a
    exact a

include b in
theorem pathCodes (hl : Base ∈ S.M) (base : Square S r F.bit) : Paths S F := by
  intro k i j
  obtain ⟨D,hd,d⟩ := stepRelation b hl k base (nearBits b hl base k)
  have U := ground_space S.forcing b
  have h := U.pairing (S.down hl (listed _ i)) (S.down hl (listed _ j))
  have hv := two hd h
  obtain ⟨R,hr,e⟩ := select U S.carrier_mem hv (Test.edge U (parameter hv 1) input (parameter hv 0))
  let Z : Set P := {p | ∃ z, condition p ≤ branches F k i j z}
  have k' (p : P) : pt p ∈ R ↔ p ∈ Z :=
    (e _).trans ((and_iff_right (S.code.tag_mem p)).trans (d i j p))
  have eq : splitSet (branches F k i j) = {p | (∀ q ≤ p, q ∉ Z) ∨ p ∈ Z} := by
    ext p
    exact or_congr (avoidJoin.trans
      ⟨by rintro a q hq ⟨u,l⟩; exact a q hq u l,fun a q hq u l => a q hq ⟨u,l⟩⟩) Iff.rfl
  unfold Split
  rw [eq]
  exact denseCode b hr k'

end IU1712.Stock
end
