import IU1712Pair
import IU1772Genuine

/-! Reading scoped formulas with parameters in the represented extension.
Only transitivity and closure under ordered pairs are needed here. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace IU1712.Code
open IUActualGroundForcing IUActualGroundForcing.Membership MixedBV.Ground
open ZFSet
variable {N : ZFSet.{u}}

structure Frame (N : ZFSet.{u}) : Prop where
  down : ∀ {x y : ZFSet}, y ∈ N → x ∈ y → x ∈ N
  pairs : ∀ {x y : ZFSet}, x ∈ N → y ∈ N → pair x y ∈ N

variable (D : Frame N)
include D

theorem unordered {x y z : ZFSet.{u}} (hz : z ∈ N) :
    BaseFormula.Unordered N x y z ↔ z = ({x,y} : ZFSet) := by
  constructor
  · rintro ⟨hx,hy,h⟩
    refine ZFSet.ext fun w => ⟨fun hw => mem_pair.mpr (h w (D.down hz hw) hw),?_⟩
    intro hw
    rcases mem_pair.mp hw with rfl|rfl
    · exact hx
    · exact hy
  · rintro rfl
    exact ⟨mem_pair.mpr (.inl rfl),mem_pair.mpr (.inr rfl),fun _ _ => mem_pair.mp⟩

theorem ordered {x y z : ZFSet.{u}} (hz : z ∈ N) :
    BaseFormula.Ordered N x y z ↔ z = pair x y := by
  constructor
  · rintro ⟨s,hs,t,ht,h,k,l⟩
    rw [(unordered D hz).mp l,(unordered D hs).mp h,(unordered D ht).mp k,pair_eq_singleton]
    rfl
  · rintro rfl
    have hs : ({x} : ZFSet) ∈ N := D.down hz (mem_insert _ _)
    have ht : ({x,y} : ZFSet) ∈ N := D.down hz (mem_pair.mpr (.inr rfl))
    exact ⟨_,hs,_,ht,(unordered D hs).mpr (pair_eq_singleton x).symm,
      (unordered D ht).mpr rfl,(unordered D hz).mpr rfl⟩

def Valid (N : ZFSet.{u}) (v : List ZFSet.{u}) := ∀ x ∈ v, x ∈ N

omit D in
theorem extend {v : List ZFSet.{u}} {x} (hv : Valid N v) (hx : x ∈ N) :
    Valid N (x :: v) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl|h
  · exact hx
  · exact hv y h

theorem term (v : List ZFSet.{u}) (hv : Valid N v) (t : Term) (hs : t.Scoped v.length) :
    t.eval v ∈ N ∧ ∀ z ∈ N, t.Denotes N v z ↔ z = t.eval v := by
  induction t with
  | var i =>
    have hi : i < v.length := of_decide_eq_true hs
    simp only [Term.eval,Term.Denotes,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
      Option.getD_some,Option.some.injEq]
    exact ⟨hv _ (List.getElem_mem hi),fun _ _ => eq_comm⟩
  | pair a b iha ihb =>
    obtain ⟨sa,sb⟩ := Bool.and_eq_true_iff.mp hs
    obtain ⟨ha,ea⟩ := iha sa
    obtain ⟨hb,eb⟩ := ihb sb
    refine ⟨D.pairs ha hb,?_⟩
    intro z hz
    rw [Term.Denotes, Term.eval, ← ordered D hz]
    constructor
    · rintro ⟨x,hx,y,hy,ax,by',h⟩
      rwa [← (ea x hx).mp ax,← (eb y hy).mp by']
    · exact fun h => ⟨_,ha,_,hb,(ea _ ha).mpr rfl,(eb _ hb).mpr rfl,h⟩

theorem interpret (v : List ZFSet.{u}) (hv : Valid N v) (φ : Formula) (hs : φ.Scoped v.length) :
    φ.Realize N v ↔ φ.eval N v := by
  induction φ generalizing v with
  | eq a b | mem a b =>
    obtain ⟨sa,sb⟩ := Bool.and_eq_true_iff.mp hs
    obtain ⟨ha,ea⟩ := term D v hv a sa
    obtain ⟨hb,eb⟩ := term D v hv b sb
    rw [Formula.Realize, Formula.eval]
    constructor
    · rintro ⟨x,hx,y,hy,ax,by',h⟩
      rwa [← (ea x hx).mp ax,← (eb y hy).mp by']
    · exact fun h => ⟨_,ha,_,hb,(ea _ ha).mpr rfl,(eb _ hb).mpr rfl,h⟩
  | conj a b iha ihb | disj a b iha ihb | imp a b iha ihb | iff a b iha ihb =>
    obtain ⟨sa,sb⟩ := Bool.and_eq_true_iff.mp hs
    rw [Formula.Realize,Formula.eval,iha v hv sa,ihb v hv sb]
  | neg a ih => rw [Formula.Realize,Formula.eval,ih v hv hs]
  | all a ih =>
    rw [Formula.Realize,Formula.eval]
    exact forall_congr' fun x => imp_congr_ctx Iff.rfl fun hx =>
      ih (x :: v) (extend hv hx) hs
  | ex a ih =>
    rw [Formula.Realize,Formula.eval]
    exact exists_congr fun x => and_congr_right fun hx =>
      ih (x :: v) (extend hv hx) hs
  | ball t a ih =>
    obtain ⟨st,sa⟩ := Bool.and_eq_true_iff.mp hs
    obtain ⟨ht,et⟩ := term D v hv t st
    rw [Formula.Realize,Formula.eval]
    constructor
    · rintro ⟨y,hy,ey,h⟩ x hx
      obtain rfl := (et _ hy).mp ey
      have hm := D.down ht hx
      exact (ih (x :: v) (extend hv hm) sa).mp (h x hm hx)
    · exact fun h => ⟨_,ht,(et _ ht).mpr rfl,fun x hm hx =>
        (ih (x :: v) (extend hv hm) sa).mpr (h x hx)⟩
  | bex t a ih =>
    obtain ⟨st,sa⟩ := Bool.and_eq_true_iff.mp hs
    obtain ⟨ht,et⟩ := term D v hv t st
    rw [Formula.Realize,Formula.eval]
    constructor
    · rintro ⟨y,hy,ey,x,hm,hx,h⟩
      obtain rfl := (et _ hy).mp ey
      exact ⟨x,hx,(ih (x :: v) (extend hv hm) sa).mp h⟩
    · rintro ⟨x,hx,h⟩
      have hm := D.down ht hx
      exact ⟨_,ht,(et _ ht).mpr rfl,x,hm,hx,(ih (x :: v) (extend hv hm) sa).mpr h⟩

omit D
variable {P : Type u} [Preorder P] {S : Stage P} {G : Set S.forcing.Conditions}
  (hM : ModelsGround S.M) (hG : Generic S.forcing G)
include hM

include hG
theorem extensionFrame : Frame (extension S.forcing G) := by
  refine ⟨fun {_ _} => extension_transitive _ _,?_⟩
  intro x y hx hy
  obtain ⟨a,ha⟩ := (Stage.rep_iff hG).mp hx
  obtain ⟨b,hb⟩ := (Stage.rep_iff hG).mp hy
  exact Stage.Represents.inside hG (Stage.rep_pair hM hG ha hb)

theorem atFilter (v : List (Stage.Domain hG)) (φ : Formula) (hs : φ.Scoped v.length) :
    Stage.sat hG v φ ↔ φ.eval (extension S.forcing G) (v.map (Stage.read hG)) := by
  refine (Stage.read_formula hM hG v φ).trans (interpret (extensionFrame hM hG) _ ?_ _ ?_)
  · intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact Stage.read_in hG a
  · rwa [List.length_map]

end IU1712.Code
end
