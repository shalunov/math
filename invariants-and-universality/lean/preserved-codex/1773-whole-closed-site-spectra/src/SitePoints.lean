import SiteBridge

/-! The external truth at the actual point is proved from NamedAt.
The internal cuts are compared only under a literal coding of the row. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1000000
noncomputable section
universe u
namespace ClosedSites
open Set Cardinal Ordinal Order Filter
open scoped Classical
open EastonGround SparseSpectrum MixedBV MixedSupport MixedSupport.Gate
open MixedBV.Ground MixedBV.Ground.Relative IUActualGroundForcing MixedBV.Internal
variable {κ : Cardinal.{u}} {A : GroundScale κ 0} {S : Set (Index κ)}
    {gch : ∀ t : Cardinal.{u}, ℵ₀ ≤ t → (2 : Cardinal) ^ t = succ t}
    {P : Type u} [Preorder P]

def pointSpectrum (A : GroundScale κ 0) (W : Point P) : Set (Iic κ.ord.cof.ord) :=
  {i | 0 < i.val ∧ IsSuccLimit i.val ∧
    ∃ l : Levels (cutSize A.ν i.val), ∃ t > 1, NamedMinimum W (.valency l) t}

def PointValues (A : GroundScale κ 0) (S : Set (Index κ)) (W : Point P) : Prop :=
  ∀ i : Iic κ.ord.cof.ord, IsSuccLimit i.val →
    let r := cutSize A.ν i.val
    let t := if i ∈ accumulation S then succ r else 1
    ∀ l : Levels r, NamedMinimum W (.ordinary l) 1 ∧
      NamedMinimum W (.bipartite l) t ∧ NamedMinimum W (.valency l) t ∧
      NamedMinimum W (.forest l) 1

theorem point_results {Z : Stage P} {G : Set Z.forcing.Conditions} {g : Generic Z.forcing G}
    {d : ∀ i, Factor (A.ν i)} (numeric : NamedValues A S d) (n : NamedAt A S Z g) :
    PointValues A S (Z.generic g).point ∧ pointSpectrum A (Z.generic g).point = accumulation S := by
  have values : PointValues A S (Z.generic g).point := by
    intro i lim
    dsimp only
    intro l
    obtain ⟨sing,nf,_⟩ := numeric i lim
    simpa only [nf,false_or,ite_false,selected_sup A S i lim] using n.singular _ sing l
  refine ⟨values,?_⟩
  ext i
  constructor
  · rintro ⟨_,lim,l,t,gt,m⟩
    by_contra h
    have v := (values _ lim l).2.2.1
    rw [ite_eq_right h] at v
    obtain ⟨J,F,e,_,ok⟩ := v.1
    exact gt.not_ge ((m.2 J _ F ok).trans_eq e)
  · intro h
    have lim := Reaches.limit h
    obtain ⟨sing,_,⟨l⟩,_⟩ := numeric i lim
    have v := (values _ lim l).2.2.1
    rw [ite_eq_left h] at v
    exact ⟨lim.pos,lim,l,_,(one_lt_aleph0.trans_le sing.aleph0_le).trans (lt_succ _),v⟩

def FilterConclusion (E : Products A gch) : Prop :=
  ∀ S (M : ZFSet.{u}) (c : Contains (ProductOrder (E S).d) M), GroundZF M →
    ∀ (G : Set (stage c).forcing.Conditions) (g : Generic (stage c).forcing G),
    PointValues A S ((stage c).generic g).point ∧
      pointSpectrum A ((stage c).generic g).point = accumulation S ∧
      pointSpectrum A ((stage c).generic g).point = names E S

theorem at_points (E : Products A gch) (named : BooleanConclusion E) : FilterConclusion E := by
  intro S M c B G g
  have n := ((E S).interpret M c B).2 G g
  obtain ⟨v,h⟩ := point_results (named.1 S).1 n.2.1
  exact ⟨v,h,h.trans (named.1 S).2.2.symm⟩

namespace Model
open ZFSet
variable {N L V : ZFSet.{u}}
local notation "encode" => MixedBV.Ground.ord

def CodesRow (A : GroundScale κ 0) (V : ZFSet.{u}) : Prop :=
  ∀ j, pair (encode (position j)) (encode (A.ν j).ord) ∈ V

theorem compare_cuts (H : Row N κ.ord.cof.ord L V) (e : CodesRow A V)
    (i : Iic κ.ord.cof.ord) :
    initialUnion L V i.val = encode (cutSize A.ν i.val).ord := by
  ext z
  rw [H.cut_iff i.property]
  constructor
  · rintro ⟨j,hj,h⟩
    rw [← H.identify (e j)] at h
    obtain ⟨a,ha,rfl⟩ := element h
    exact order_code.mpr (ha.trans_le (ord_le_ord.mpr (to_cutSize hj)))
  · intro h
    obtain ⟨a,ha,rfl⟩ := element h
    obtain ⟨j,hj,ha⟩ := above_iff.mp (Cardinal.lt_ord.mp ha)
    refine ⟨j,hj,?_⟩
    rw [← H.identify (e j)]
    exact order_code.mpr (Cardinal.lt_ord.mpr ha)

theorem aligned (H : Row N κ.ord.cof.ord L V) (e : CodesRow A V) :
    L = encode κ.ord ∧ ∀ i : Iic κ.ord.cof.ord,
      initialUnion L V i.val = encode (cutSize A.ν i.val).ord := by
  have last := compare_cuts H e ⟨κ.ord.cof.ord,mem_Iic.mpr le_rfl⟩
  change initialUnion L V κ.ord.cof.ord = encode (cutSize A.ν κ.ord.cof.ord).ord at last
  rw [H.last,terminal A] at last
  exact ⟨last,compare_cuts H e⟩

end Model
end ClosedSites
end
