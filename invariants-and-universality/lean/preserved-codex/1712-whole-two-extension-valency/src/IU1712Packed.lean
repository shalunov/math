import IU1712Branches
/-! One internal packed graph family and all the original readability fields from coefficient tables. -/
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

def Bundle (S : Stage P) (s : Slots J K) (H : J → Matrix) : Prop :=
  Bits S s (duo (ordSlots r.ord) (ordSlots r.ord)) (fun i z => (H i).bit z.1 z.2)

variable {s : Slots J K} {H : J → BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage r)}

include b in
theorem component (hk : K ∈ S.M) (hl : Base ∈ S.M) (h : Bundle S s H) (i : J) :
    Square S r (H i).bit := row b hk ((ground_space S.forcing b).prod hl hl) h i

include b in
theorem pack (hk : K ∈ S.M) (hl : Base ∈ S.M) (h : Bundle S s H) :
    packHosts s (fun i => traceSet g r (H i).bit) ∈ Ext := by
  have U := generic_space b g
  have inc := ground_subset_extension S.forcing (b.basic.checkFragment S.forcing) g
  have hsq := (ground_space S.forcing b).prod hl hl
  obtain ⟨D,hd,_,d⟩ := readBits b g hk hsq h
  obtain ⟨Y,hy,y⟩ := U.power (inc hsq)
  have hv := two (inc hsq) hd
  obtain ⟨F,hf,sub,f⟩ := cutPairs U (inc hk) hy hv
    (d := fun i A => ∀ z ∈ prod Base Base, z ∈ A ↔ pair i z ∈ D)
    (Test.every U (parameter hv 0).up.up ((Test.mem Slot.new Slot.new.up).iff
      (Test.edge U Slot.new.up.up Slot.new (parameter hv 1).up.up.up)))
  let T := fun i => traceSet g r (H i).bit
  have cert (i : J) : T i ∈ Y := (y _).mpr ⟨traceMem b g hl (component b hk hl h i),
    fun _ e => mem_prod.mpr ((traceShape g (H i)).1 _ e)⟩
  have read (i : J) (z : ZFSet.{u}) (hz : z ∈ prod Base Base) :
      z ∈ T i ↔ pair (s.key i) z ∈ D := by
    obtain ⟨⟨w,t⟩,rfl⟩ := (duo (ordSlots _) (ordSlots _)).onto _ hz
    exact (traceSet_trace g _ w t).trans (d i (w,t)).symm
  have eq : packHosts s T = F := by
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
      exact (f _ _).mpr ⟨s.mem i,cert i,read i⟩
    · intro hz
      obtain ⟨x,hx,A,ha,rfl⟩ := mem_prod.mp (sub hz)
      obtain ⟨i,rfl⟩ := s.onto _ hx
      have a := ((f _ _).mp hz).2.2
      have e : T i = A := by
        apply ZFSet.ext
        intro w
        by_cases hw : w ∈ prod Base Base
        · exact (read _ _ hw).trans (a _ hw).symm
        · exact iff_of_false (fun h => hw (((y _).mp (cert i)).2 h))
            (fun h => hw (((y _).mp ha).2 h))
      exact ZFSet.mem_range.mpr ⟨i,congrArg (pair (s.key i)) e⟩
  exact eq.symm ▸ hf

include b in
theorem packedName (hk : K ∈ S.M) (hl : Base ∈ S.M) (h : Bundle S s H) :
    ∃ n : Raw, n.get G = packHosts s (fun i => traceSet g r (H i).bit) :=
  code_exists (pack b g hk hl h)

variable {A T : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage r)} {a : PosetRO P}
  {f : DeltaCount.Stage r → DeltaCount.Stage r → PosetRO P}

/-- The reverse arrays are the particular witnesses used in the
preserved Readable predicate. No replacement of a chosen witness is implicit. -/
def Coefficients (S : Stage P) (e : (mode l m).sends (P := P) a A T f) : Prop :=
  Square S r f ∧ ∀ hv : (mode l m).val, ∀ x y, Square S r (reverseRow e hv x y)

include b in
theorem readable (hl : Base ∈ S.M) (da : Square S r A.bit) (dt : Square S r T.bit)
    {e : (mode l m).sends (P := P) a A T f} (h : Coefficients S e) : Readable g e := by
  refine ⟨traceMem b g hl h.1,fun x => incSplit b hl (row b hl hl h.1 x),
    fun hv x y => traceMem b g hl (h.2 hv x y),?_,fun _ =>
      ⟨pathCodes b hl da,pathCodes b hl dt⟩⟩
  intro hv x y w
  exact incSplit b hl (incMeet b hl (row b hl hl (h.2 hv x y) w) (row b hl hl da x))

end IU1712.Stock
end
