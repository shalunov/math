import IU1712GroundRows
/-! The eight potential valency-map failures as a single membership formula. -/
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

variable {N : ZFSet.{u}} {A : Type (u+1)} {c : Env N A}

def fourTest (U : Space N) {d x y i j p : A → ZFSet.{u}} (hd : Slot c d)
    (hx : Slot c x) (hy : Slot c y) (hi : Slot c i) (hj : Slot c j) (hp : Slot c p) :
    Test c (fun w => Cell N (d w) (pair (x w) (y w)) (pair (i w) (j w)) (p w)) := by
  have q := Test.ex (Test.ex ((Test.pairIs U hx.up.up hy.up.up Slot.new.up).and
    ((Test.pairIs U hi.up.up hj.up.up Slot.new).and
      (cellTest U hd.up.up Slot.new.up Slot.new hp.up.up))))
  apply q.iff_of
  intro w hw
  constructor
  · rintro ⟨a,_,t,_,e,k,h⟩
    change a = pair (x w) (y w) at e
    change t = pair (i w) (j w) at k
    subst a t
    exact h
  · exact fun h => ⟨_,U.pairing (hx.inside hw) (hy.inside hw),
      _,U.pairing (hi.inside hw) (hj.inside hw),rfl,rfl,h⟩

def Miss (N C O D x y p : ZFSet.{u}) : Prop :=
  ∀ q ∈ C, pair q p ∈ O → ¬ Cell N D x y q

def missTest (U : Space N) {k o d x y p : A → ZFSet.{u}} (hk : Slot c k)
    (ho : Slot c o) (hd : Slot c d) (hx : Slot c x) (hy : Slot c y) (hp : Slot c p) :
    Test c (fun w => Miss N (k w) (o w) (d w) (x w) (y w) (p w)) :=
  Test.every U hk ((Test.edge U Slot.new hp.up ho.up).imp
    (cellTest U hd.up hx.up hy.up Slot.new).not)

def Hole (N L C O D R x i y p : ZFSet.{u}) : Prop :=
  ∀ q ∈ C, pair q p ∈ O → ∀ z ∈ L,
    ¬ (Cell N R (pair x i) (pair y z) q ∧ Cell N D x z q)

def holeTest (U : Space N) {l k o d r x i y p : A → ZFSet.{u}} (hl : Slot c l)
    (hk : Slot c k) (ho : Slot c o) (hd : Slot c d) (hr : Slot c r)
    (hx : Slot c x) (hi : Slot c i) (hy : Slot c y) (hp : Slot c p) :
    Test c (fun w => Hole N (l w) (k w) (o w) (d w) (r w) (x w) (i w) (y w) (p w)) :=
  Test.every U hk ((Test.edge U Slot.new hp.up ho.up).imp
    (Test.every U hl.up ((fourTest U hr.up.up hx.up.up hi.up.up hy.up.up Slot.new Slot.new.up).and
      (cellTest U hd.up.up hx.up.up Slot.new Slot.new.up)).not))

def Failures (N L K O D H F R P : ZFSet.{u}) : Prop :=
  ((∃ x ∈ L, (∀ q ∈ K, (pair q P ∈ O → (∀ i ∈ L, (¬ Cell N F x i q))))) ∨
  ((∃ x ∈ L, (∃ i ∈ L, (∃ j ∈ L, (i ≠ j ∧ (Cell N F x i P ∧ Cell N F x j P))))) ∨
  ((∃ x ∈ L, (∃ z ∈ L, (∃ i ∈ L, (x ≠ z ∧ (Cell N F x i P ∧ Cell N F z i P))))) ∨
  ((∃ x ∈ L, (∃ z ∈ L, (∃ i ∈ L, (∃ j ∈ L, (Cell N F x i P ∧ (Cell N F z j P ∧ (Cell N D x z P ∧ Miss N K O H i j P))))))) ∨
  ((∃ x ∈ L, (∃ z ∈ L, (∃ i ∈ L, (∃ j ∈ L, (Cell N F x i P ∧ (Cell N F z j P ∧ (Cell N H i j P ∧ Miss N K O D x z P))))))) ∨
  ((∃ x ∈ L, (∃ i ∈ L, (∃ y ∈ L, (Cell N F x i P ∧ (Cell N H i y P ∧ Hole N L K O D R x i y P))))) ∨
  ((∃ x ∈ L, (∃ i ∈ L, (∃ y ∈ L, (∃ z ∈ L, (∃ t ∈ L, (y ≠ z ∧ (Cell N F x i P ∧ (Cell N R (pair x i) (pair y t) P ∧ Cell N R (pair x i) (pair z t) P)))))))) ∨
  (∃ x ∈ L, (∃ i ∈ L, (∃ y ∈ L, (∃ z ∈ L, (∃ t ∈ L, (z ≠ t ∧ (Cell N F x i P ∧ (Cell N R (pair x i) (pair y z) P ∧ Cell N R (pair x i) (pair y t) P)))))))))))))))

def failTest (U : Space N) {l k o d h f r p : A → ZFSet.{u}}
    (hl : Slot c l) (hk : Slot c k) (ho : Slot c o) (hd : Slot c d) (hh : Slot c h) (hf : Slot c f) (hr : Slot c r) (hp : Slot c p) :
    Test c (fun w => Failures N (l w) (k w) (o w) (d w) (h w) (f w) (r w) (p w)) :=
  (Test.or (Test.someIn U hl (Test.every U hk.up (Test.imp (Test.edge U Slot.new hp.up.up ho.up.up)
    (Test.every U hl.up.up (Test.not (cellTest U hf.up.up.up Slot.new.up.up Slot.new Slot.new.up))))))
    (Test.or (Test.someIn U hl (Test.someIn U hl.up (Test.someIn U hl.up.up (Test.and (Test.not (Test.eq Slot.new.up Slot.new))
    (Test.and (cellTest U hf.up.up.up Slot.new.up.up Slot.new.up hp.up.up.up)
    (cellTest U hf.up.up.up Slot.new.up.up Slot.new hp.up.up.up))))))
    (Test.or (Test.someIn U hl (Test.someIn U hl.up (Test.someIn U hl.up.up (Test.and (Test.not (Test.eq Slot.new.up.up Slot.new.up))
    (Test.and (cellTest U hf.up.up.up Slot.new.up.up Slot.new hp.up.up.up)
    (cellTest U hf.up.up.up Slot.new.up Slot.new hp.up.up.up))))))
    (Test.or (Test.someIn U hl (Test.someIn U hl.up (Test.someIn U hl.up.up (Test.someIn U hl.up.up.up (Test.and (cellTest U hf.up.up.up.up Slot.new.up.up.up Slot.new.up hp.up.up.up.up)
    (Test.and (cellTest U hf.up.up.up.up Slot.new.up.up Slot.new hp.up.up.up.up)
    (Test.and (cellTest U hd.up.up.up.up Slot.new.up.up.up Slot.new.up.up hp.up.up.up.up)
    (missTest U hk.up.up.up.up ho.up.up.up.up hh.up.up.up.up Slot.new.up Slot.new hp.up.up.up.up))))))))
    (Test.or (Test.someIn U hl (Test.someIn U hl.up (Test.someIn U hl.up.up (Test.someIn U hl.up.up.up (Test.and (cellTest U hf.up.up.up.up Slot.new.up.up.up Slot.new.up hp.up.up.up.up)
    (Test.and (cellTest U hf.up.up.up.up Slot.new.up.up Slot.new hp.up.up.up.up)
    (Test.and (cellTest U hh.up.up.up.up Slot.new.up Slot.new hp.up.up.up.up)
    (missTest U hk.up.up.up.up ho.up.up.up.up hd.up.up.up.up Slot.new.up.up.up Slot.new.up.up hp.up.up.up.up))))))))
    (Test.or (Test.someIn U hl (Test.someIn U hl.up (Test.someIn U hl.up.up (Test.and (cellTest U hf.up.up.up Slot.new.up.up Slot.new.up hp.up.up.up)
    (Test.and (cellTest U hh.up.up.up Slot.new.up Slot.new hp.up.up.up)
    (holeTest U hl.up.up.up hk.up.up.up ho.up.up.up hd.up.up.up hr.up.up.up Slot.new.up.up Slot.new.up Slot.new hp.up.up.up))))))
    (Test.or (Test.someIn U hl (Test.someIn U hl.up (Test.someIn U hl.up.up (Test.someIn U hl.up.up.up (Test.someIn U hl.up.up.up.up (Test.and (Test.not (Test.eq Slot.new.up.up Slot.new.up))
    (Test.and (cellTest U hf.up.up.up.up.up Slot.new.up.up.up.up Slot.new.up.up.up hp.up.up.up.up.up)
    (Test.and (fourTest U hr.up.up.up.up.up Slot.new.up.up.up.up Slot.new.up.up.up Slot.new.up.up Slot.new hp.up.up.up.up.up)
    (fourTest U hr.up.up.up.up.up Slot.new.up.up.up.up Slot.new.up.up.up Slot.new.up Slot.new hp.up.up.up.up.up)))))))))
    (Test.someIn U hl (Test.someIn U hl.up (Test.someIn U hl.up.up (Test.someIn U hl.up.up.up (Test.someIn U hl.up.up.up.up (Test.and (Test.not (Test.eq Slot.new.up Slot.new))
    (Test.and (cellTest U hf.up.up.up.up.up Slot.new.up.up.up.up Slot.new.up.up.up hp.up.up.up.up.up)
    (Test.and (fourTest U hr.up.up.up.up.up Slot.new.up.up.up.up Slot.new.up.up.up Slot.new.up.up Slot.new.up hp.up.up.up.up.up)
    (fourTest U hr.up.up.up.up.up Slot.new.up.up.up.up Slot.new.up.up.up Slot.new.up.up Slot.new hp.up.up.up.up.up))))))))))))))))

end IU1712.Stock
end
