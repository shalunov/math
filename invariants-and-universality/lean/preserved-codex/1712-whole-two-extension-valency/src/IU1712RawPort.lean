import IU1712RawHost
/-! A uniform name for the least live port injection, from the literal bound and row table. -/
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

variable {N : ZFSet.{u}} {A : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage r)}
  {x : DeltaCount.Stage r} {p : P}
open MixedBV.Ground.Relative.Code

def portTest (U : Space N) :=
  Test.ex (Test.ex ((Test.pairIs U Slot.new.up Slot.new (arg N 0).up.up).and
    ((Test.edge U Slot.new Slot.new.up (arg N 1).up.up).and (Test.every U Slot.new
      (Test.edge U Slot.new Slot.new.up.up (arg N 1).up.up.up).not))))

def portSentence (U : Space N) := (portTest U).code

theorem portSpec {M : ZFSet.{u}} (W : Space M) (U : Space N) {v : ℕ → ZFSet.{u}}
    (hv : Params N v) :
    Holds N v (portSentence W) ↔ ∃ y ∈ N, ∃ i ∈ N, v 0 = pair y i ∧
      pair i y ∈ v 1 ∧ ∀ j ∈ i, pair j y ∉ v 1 := by
  have eq : portSentence W = portSentence U := rfl
  rw [eq]
  exact (portTest U).sound v hv

include b in
theorem portRaw (hl : Base ∈ S.M) (w : Port A x p) (h : portBits S w) :
    ∃ n : Raw, ∀ {G : Set S.forcing.Conditions} (g : Generic S.forcing G),
      n.get G = portCode g w := by
  have W := ground_space S.forcing b
  have hk := portLimit (S := S) hl w
  obtain ⟨n,read⟩ := uniform b (W.prod hk hl) h
  let L := old b S.forcing hl
  let k := old b S.forcing hk
  let t := cross b L k
  let o := Relative.Code.pick b n n t (portSentence W)
  refine ⟨o,?_⟩
  intro G g
  have U := generic_space b g
  have inc := ground_subset_extension S.forcing (b.basic.checkFragment S.forcing) g
  let D := n.get G
  let F := o.get G
  have d (j : w.k.ord.ToType) (y : Vtx) : pair (atOrd _ j) (lab y) ∈ D ↔
      (S.generic g).point.sees (w.row j y) := (read g).2 (j,y)
  have te : t.get G = prod Base (ord w.k.ord) := by
    rw [show t = cross b L k from rfl,cross_get b _ _ g,old_get b hl g,old_get b hk g]
  have s : F ⊆ prod Base (ord w.k.ord) := by
    rw [← te]
    exact fun z hz => ((pick_get b n n t _ g z).mp hz).1
  have k (y i : ZFSet.{u}) : pair y i ∈ F ↔ y ∈ Base ∧ i ∈ ord w.k.ord ∧
      pair i y ∈ D ∧ ∀ j ∈ i, pair j y ∉ D := by
    have test := pick_get b n n t (portSentence W) g (pair y i)
    refine test.trans ?_
    constructor
    · rintro ⟨e,v⟩
      obtain ⟨a,_,c,_,u,t',l⟩ := (portSpec W U
        ((two (n.mem G) (n.mem G)).cons (U.down (t.mem G) e))).mp v
      obtain ⟨rfl,rfl⟩ := pair_inj.mp u
      rw [te,pair_mem_prod] at e
      exact ⟨e.1,e.2,t',l⟩
    rintro ⟨hy,hi,j,e⟩
    have a := U.down (inc hl) hy
    have c := U.down (inc hk) hi
    exact ⟨by rw [te,pair_mem_prod];exact ⟨hy,hi⟩,(portSpec W U
      ((two (n.mem G) (n.mem G)).cons (U.pairing a c))).mpr ⟨_,a,_,c,rfl,j,e⟩⟩
  have least (y : live g w) (j : w.k.ord.ToType) (a : (S.generic g).point.sees (w.row j y.val)) :
      ¬ j < first g w y := wellFounded_lt.not_lt_min
        {i | (S.generic g).point.sees (w.row i y.val)} a
  have eq : portCode g w = F := by
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨y,rfl⟩ := ZFSet.mem_range.mp hz
      refine (k _ _).mpr ⟨listed _ y.val,listed _ (first g w y),
        (d _ _).mpr (first_hit g w y),?_⟩
      intro t ht e
      have sub : t ∈ ord w.k.ord := by
        obtain ⟨j,hj⟩ := (Stage.ordinal_elements (first g w y).toOrd.val _).mp ht
        rw [hj]
        exact ZFSet.mk_mem_iff.mpr (ordPreset_mem_of_lt
          (j.toOrd.property.trans (first g w y).toOrd.property))
      obtain ⟨j,rfl⟩ := (ordSlots _).onto _ sub
      exact least y j ((d _ _).mp e) ((listed_lt _).mp ht)
    · intro hz
      obtain ⟨y,hy,i,hi,rfl⟩ := mem_prod.mp (s hz)
      obtain ⟨j,rfl⟩ := (ordSlots _).onto _ hi
      obtain ⟨t,rfl⟩ := (ordSlots _).onto _ hy
      obtain ⟨_,_,a,n⟩ := (k _ _).mp hz
      have live' := (d j t).mp a
      let y : live g w := ⟨t,j,live'⟩
      have e : first g w y = j := le_antisymm (not_lt.mp (least y j live'))
        (not_lt.mp (fun lt => n _ ((listed_lt _).mpr lt) ((d _ _).mpr (first_hit g w y))))
      apply ZFSet.mem_range.mpr
      exact ⟨y,congrArg (pair (lab t)) (congrArg (atOrd _) e)⟩
  exact eq.symm

end IU1712.Stock
end
