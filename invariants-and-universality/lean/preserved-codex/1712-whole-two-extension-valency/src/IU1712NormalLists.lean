import IU1712FamilyRows
/-! One coded bundle of Boolean presentations for every original internal family, independent of the obstruction book. -/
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

variable {s : Slots J K} {N : ZFSet.{u}} {A : Type (u+1)} {c : Env N A}
  {f : (J × DeltaCount.Stage r) → DeltaCount.Stage r → PosetRO P}

def frontTest (U : Space N) {d x i j p : A → ZFSet.{u}} (hd : Slot c d)
    (hx : Slot c x) (hi : Slot c i) (hj : Slot c j) (hp : Slot c p) :
    Test c (fun w => Cell N (d w) (pair (x w) (i w)) (j w) (p w)) := by
  have q := Test.ex ((Test.pairIs U hx.up hi.up Slot.new).and
    (cellTest U hd.up Slot.new hj.up hp.up))
  apply q.iff_of
  intro w hw
  constructor
  · rintro ⟨z,_,e,h⟩
    change z = pair (x w) (i w) at e
    exact e ▸ h
  · exact fun h => ⟨_,U.pairing (hx.inside hw) (hi.inside hw),rfl,h⟩

def nested (U : Space N) {x i j p : A → ZFSet.{u}} (hx : Slot c x)
    (hi : Slot c i) (hj : Slot c j) (hp : Slot c p) :
    Test c (fun w => p w = pair (x w) (pair (i w) (j w))) := by
  have q := Test.ex ((Test.pairIs U hi.up hj.up Slot.new).and
    (Test.pairIs U hx.up Slot.new hp.up))
  apply q.iff_of
  intro w hw
  constructor
  · rintro ⟨z,_,e,h⟩
    change z = pair (i w) (j w) at e
    exact e ▸ h
  · exact fun h => ⟨_,U.pairing (hi.inside hw) (hj.inside hw),rfl,h⟩

include b in
theorem cleanBundle (hk : K ∈ S.M) (hl : Base ∈ S.M)
    (h : Bits S (duo s (ordSlots r.ord)) (ordSlots r.ord) f) : Bundle S s (clean f) := by
  have U := ground_space S.forcing b
  obtain ⟨D,hd,a⟩ := cells b (U.prod hk hl) hl h
  have args := (two hl hd).cons hk
  let pred (z p : ZFSet.{u}) := ∃ i ∈ K, ∃ x ∈ Base, ∃ y ∈ Base,
    z = pair i (pair x y) ∧ x ≠ y ∧ Cell S.M D (pair i x) y p ∧ Cell S.M D (pair i y) x p
  obtain ⟨R,hr,_,e⟩ := cutPairs U (U.prod hk (U.prod hl hl)) S.carrier_mem args (d := pred)
    (Test.someIn U (parameter args 0).up.up (Test.someIn U (parameter args 1).up.up.up
      (Test.someIn U (parameter args 1).up.up.up.up
        ((nested U Slot.new.up.up Slot.new.up Slot.new Slot.new.up.up.up.up).and
          ((Test.eq Slot.new.up Slot.new).not.and
            ((frontTest U (parameter args 2).up.up.up.up.up Slot.new.up.up Slot.new.up Slot.new
              Slot.new.up.up.up).and
             (frontTest U (parameter args 2).up.up.up.up.up Slot.new.up.up Slot.new Slot.new.up
              Slot.new.up.up.up)))))))
  refine ⟨R,hr,?_⟩
  rintro ⟨i,x,y⟩ p
  change pair (pair (s.key i) (pair (lab x) (lab y))) (pt p) ∈ R ↔ condition p ≤ (clean f i).bit x y
  have u := pair_mem_prod.mpr ⟨s.mem i,pair_mem_prod.mpr ⟨listed _ x,listed _ y⟩⟩
  rw [e,and_iff_right u,and_iff_right (S.code.tag_mem p)]
  constructor
  · rintro ⟨j,_,v,_,w,_,z,ne,k,t⟩
    obtain ⟨rfl,zz⟩ := pair_inj.mp z
    obtain ⟨rfl,rfl⟩ := pair_inj.mp zz
    have n : x ≠ y := fun q => ne (congrArg (atOrd r.ord) q)
    simp only [clean,ite_eq_right n]
    exact le_inf ((a (i,x) y p).mp k) ((a (i,y) x p).mp t)
  intro q
  simp only [clean] at q
  split at q
  · exact (IU1637.condition_nonzero p (bot_unique q)).elim
  rename_i n
  exact ⟨_,s.mem i,_,listed _ x,_,listed _ y,rfl,fun z => n (listed_inj _ z),
    (a (i,x) y p).mpr (q.trans inf_le_left),(a (i,y) x p).mpr (q.trans inf_le_right)⟩

include b ac in
theorem normalRosters (hr : 0 < r) (hk : K ∈ S.M) (hl : Base ∈ S.M) (l : Levels r)
    (s : Slots J K) : NormalLists g l s := by
  intro F hf h
  have U := ground_space S.forcing b
  have inc := ground_subset_extension S.forcing (b.basic.checkFragment S.forcing) g
  obtain ⟨D,hd,hb,read⟩ := flatten (generic_space b g) (inc hk) (inc hl) hf h
  obtain ⟨f,t,k⟩ := relation b g (U.prod hk hl) hl (duo s (ordSlots _)) (ordSlots _) hd
  obtain ⟨p,hp,u⟩ := commonMask b ac g hr (U.prod hk hl) hl hd hb t k
  let z := fun i j => condition p ⊓ f i j
  have v : Bits S (duo s (ordSlots r.ord)) (ordSlots r.ord) z :=
    incMeet b (U.prod (U.prod hk hl) hl) (cone b (U.prod (U.prod hk hl) hl) _ p) t
  refine ⟨clean z,cleanCap l u,cleanBundle b hk hl v,?_⟩
  intro i Y iy x y
  have e (x y : Vtx) : pair (lab x) (lab y) ∈ Y ↔ (S.generic g).point.sees (f (i,x) y) :=
    (read _ (s.mem i) _ iy _ (listed _ x) _ (listed _ y)).symm.trans (k (i,x) y)
  have a : (S.generic g).point.sees (condition p) := ⟨p,hp,le_rfl⟩
  constructor
  · intro edge
    obtain ⟨ne,bk⟩ := (family_entry h iy).2.2.1.2 _ (listed _ x) _ (listed _ y) edge
    have n : x ≠ y := fun q => ne (congrArg (atOrd r.ord) q)
    simp only [clean,ite_eq_right n]
    exact (S.generic g).point.meet ((S.generic g).point.meet a ((e _ _).mp edge))
      ((S.generic g).point.meet a ((e _ _).mp bk))
  intro hit
  simp only [clean] at hit
  split at hit
  · exact ((S.generic g).point.proper hit).elim
  exact (e _ _).mpr ((S.generic g).point.up (inf_le_left.trans inf_le_right) hit)

end IU1712.Stock
end
