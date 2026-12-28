import IU1712Uniform
/-! A uniform name for an entire packed roster by genuine Separation on a product of a named domain and a named power. -/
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

variable {N : ZFSet.{u}} {s : Slots J K} {H : J → BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage r)}
open MixedBV.Ground.Relative.Code

def groupTest (U : Space N) :=
  Test.ex (Test.ex ((Test.pairIs U Slot.new.up Slot.new (arg N 0).up.up).and
    (Test.every U (arg N 1).up.up ((Test.mem Slot.new Slot.new.up).iff
      (Test.edge U Slot.new.up.up Slot.new (arg N 2).up.up.up)))))

def groupCode (U : Space N) := (groupTest U).code

theorem groupSpec {M : ZFSet.{u}} (W : Space M) (U : Space N) {v : ℕ → ZFSet.{u}}
    (hv : Params N v) :
    Holds N v (groupCode W) ↔ ∃ i ∈ N, ∃ Y ∈ N, v 0 = pair i Y ∧
      ∀ z ∈ v 1, z ∈ Y ↔ pair i z ∈ v 2 := by
  have eq : groupCode W = groupCode U := rfl
  rw [eq]
  exact (groupTest U).sound v hv

include b in
theorem hostRaw (hk : K ∈ S.M) (hl : Base ∈ S.M) (h : Bundle S s H) :
    ∃ n : Raw, ∀ {G : Set S.forcing.Conditions} (g : Generic S.forcing G),
      n.get G = packHosts s (fun i => traceSet g r (H i).bit) := by
  have W := ground_space S.forcing b
  have hsq := W.prod hl hl
  obtain ⟨n,read⟩ := uniform b (W.prod hk hsq) h
  let a := old b S.forcing hsq
  let k := old b S.forcing hk
  let y := power b a
  let t := cross b k y
  refine ⟨Relative.Code.pick b a n t (groupCode W),?_⟩
  intro G g
  have U := generic_space b g
  have eq : t.get G = prod K (y.get G) := by
    rw [show t = cross b k y from rfl,cross_get b _ _ g,old_get b hk g]
  have bank : Pow (extension S.forcing G) (prod Base Base) (y.get G) := by
    have u := power_get b a g
    rw [show a.get G = prod Base Base from old_get b hsq g] at u
    exact u
  let f := fun i => traceSet g r (H i).bit
  have cert (i : J) : f i ∈ y.get G := (bank.2 _).mpr
    ⟨traceMem b g hl (component b hk hl h i),fun _ e => mem_prod.mpr ((traceShape g (H i)).1 _ e)⟩
  have key (i : J) (z : ZFSet.{u}) (hz : z ∈ prod Base Base) :
      z ∈ f i ↔ pair (s.key i) z ∈ n.get G := by
    obtain ⟨⟨x,v⟩,rfl⟩ := (duo (ordSlots _) (ordSlots _)).onto _ hz
    exact (traceSet_trace g _ x v).trans ((read g).2 (i,x,v)).symm
  apply ZFSet.ext
  intro z
  rw [pick_get b _ _ _ _ g]
  have spec (hz : z ∈ t.get G) : Holds (extension S.forcing G) (push z (push (a.get G) (fun _ => n.get G)))
      (groupCode W) ↔ ∃ i ∈ extension S.forcing G, ∃ Y ∈ extension S.forcing G, z = pair i Y ∧
        ∀ w ∈ prod Base Base, w ∈ Y ↔ pair i w ∈ n.get G := by
    have e := groupSpec W U (((two (a.mem G) (n.mem G)).cons (U.down (t.mem G) hz)))
    rw [show a.get G = prod Base Base from old_get b hsq g] at e ⊢
    exact e
  constructor
  · rintro ⟨hz,d⟩
    obtain ⟨i,_,Y,_,rfl,p⟩ := (spec hz).mp d
    rw [eq,pair_mem_prod] at hz
    obtain ⟨j,rfl⟩ := s.onto _ hz.1
    have e : f j = Y := by
      apply ZFSet.ext
      intro w
      by_cases hw : w ∈ prod Base Base
      · exact (key _ _ hw).trans (p _ hw).symm
      · exact iff_of_false (fun x => hw (((bank.2 _).mp (cert j)).2 x))
          (fun x => hw (((bank.2 _).mp hz.2).2 x))
    exact ZFSet.mem_range.mpr ⟨j,congrArg (pair (s.key j)) e⟩
  intro hz
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
  have hit : pair (s.key i) (f i) ∈ t.get G := by rw [eq,pair_mem_prod]; exact ⟨s.mem i,cert i⟩
  have hK := ground_subset_extension S.forcing (b.basic.checkFragment S.forcing) g hk
  exact ⟨hit,(spec hit).mpr ⟨_,U.down hK (s.mem i),_,U.down bank.1 (cert i),rfl,key i⟩⟩

end IU1712.Stock
end
