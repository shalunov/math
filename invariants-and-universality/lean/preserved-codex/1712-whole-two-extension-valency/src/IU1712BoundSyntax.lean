import IU1712BoundRows
/-! Ground coefficients of arbitrary internal rectangular relations. A pure membership test for simultaneous row failures. -/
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

variable {N D : ZFSet.{u}} {A : Type (u+1)} {c : Env N A}

theorem representation (x : ZFSet.{u}) : ∃ v, ZFSet.mk v = x := by
  exact Quotient.inductionOn x (fun v => ⟨v,rfl⟩)

include b in
theorem relation (hx : X ∈ S.M) (hy : Y ∈ S.M) (s : Slots I X) (t : Slots J Y)
    (hd : D ∈ Ext) :
    ∃ f : I → J → Alg, Bits S s t f ∧
      ∀ i j, pair (s.key i) (t.key j) ∈ D ↔ (S.generic g).point.sees (f i j) := by
  obtain ⟨e,he,hn,rfl⟩ := (mem_extension _ _ _).mp hd
  have rep : Stage.Represents g (S.decode e) (val S.forcing G e) :=
    ⟨e,he,hn,by rw [Name.beq_refl]; exact (S.generic g).point.top,rfl⟩
  choose a ak using fun i => representation (s.key i)
  choose d dk using fun j => representation (t.key j)
  refine ⟨fun i j => Name.mem (Name.pair (Name.check (a i)) (Name.check (d j))) (S.decode e),?_,?_⟩
  · have h := checkedRows b (duo s t) ((ground_space S.forcing b).prod hx hy)
      (fun z => groundPair (a z.1) (d z.2)) (fun z => by
        change pair (s.key z.1) (t.key z.2) = pair (ZFSet.mk (a z.1)) (ZFSet.mk (d z.2))
        rw [ak,dk]) he
    simp only [Name.check_groundPair] at h
    exact h
  intro i j
  rw [← ak,← dk]
  exact Stage.edge_iff b.basic g
    (Stage.rep_check b.basic g _ ((ak i).symm ▸ S.down hx (s.mem i)))
    (Stage.rep_check b.basic g _ ((dk j).symm ▸ S.down hy (t.mem j))) rep

def tripleTest (U : Space N) {d x i j p : A → ZFSet.{u}} (hd : Slot c d)
    (hx : Slot c x) (hi : Slot c i) (hj : Slot c j) (hp : Slot c p) :
    Test c (fun w => Cell N (d w) (x w) (pair (i w) (j w)) (p w)) := by
  have q := Test.ex ((Test.pairIs U hi.up hj.up Slot.new).and
    (cellTest U hd.up hx.up Slot.new hp.up))
  apply q.iff_of
  intro w hw
  constructor
  · rintro ⟨z,_,e,h⟩
    change z = pair (i w) (j w) at e
    exact e ▸ h
  · exact fun h => ⟨_,U.pairing (hi.inside hw) (hj.inside hw),rfl,h⟩

def Breaks (N X L K O D T W p : ZFSet.{u}) : Prop :=
  (∃ x ∈ X, ∀ q ∈ K, pair q p ∈ O → ∀ a ∈ L, ¬ Cell N T x a q) ∨
  (∃ x ∈ X, ∃ y ∈ L, ∃ z ∈ L, ∃ i ∈ L, y ≠ z ∧ Cell N W x (pair y i) p ∧
    Cell N W x (pair z i) p) ∨
  (∃ x ∈ X, ∃ a ∈ L, ∃ y ∈ L, Cell N T x a p ∧ Cell N D x y p ∧
    ∀ q ∈ K, pair q p ∈ O → ∀ i ∈ L, i ∈ a → ¬ Cell N W x (pair y i) q)

def breaksTest (U : Space N) {x l k o d t v p : A → ZFSet.{u}} (hx : Slot c x)
    (hl : Slot c l) (hk : Slot c k) (ho : Slot c o) (hd : Slot c d) (ht : Slot c t)
    (hv : Slot c v) (hp : Slot c p) :
    Test c (fun w => Breaks N (x w) (l w) (k w) (o w) (d w) (t w) (v w) (p w)) :=
  Test.or
    (Test.someIn U hx (Test.every U hk.up ((Test.edge U Slot.new hp.up.up ho.up.up).imp
      (Test.every U hl.up.up (cellTest U ht.up.up.up Slot.new.up.up Slot.new Slot.new.up).not))))
    (Test.or
      (Test.someIn U hx (Test.someIn U hl.up (Test.someIn U hl.up.up (Test.someIn U hl.up.up.up
        ((Test.eq Slot.new.up.up Slot.new.up).not.and
          ((tripleTest U hv.up.up.up.up Slot.new.up.up.up Slot.new.up.up Slot.new hp.up.up.up.up).and
            (tripleTest U hv.up.up.up.up Slot.new.up.up.up Slot.new.up Slot.new hp.up.up.up.up)))))))
      (Test.someIn U hx (Test.someIn U hl.up (Test.someIn U hl.up.up
        ((cellTest U ht.up.up.up Slot.new.up.up Slot.new.up hp.up.up.up).and
          ((cellTest U hd.up.up.up Slot.new.up.up Slot.new hp.up.up.up).and
            (Test.every U hk.up.up.up ((Test.edge U Slot.new hp.up.up.up.up ho.up.up.up.up).imp
              (Test.every U hl.up.up.up.up ((Test.mem Slot.new Slot.new.up.up.up).imp
                (tripleTest U hv.up.up.up.up.up Slot.new.up.up.up.up Slot.new.up.up
                  Slot.new Slot.new.up).not))))))))))

end IU1712.Stock
end
