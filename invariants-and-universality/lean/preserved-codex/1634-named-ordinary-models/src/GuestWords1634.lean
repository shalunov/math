import BundleLabels1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (U : Space M) {Y V G C H : ZFSet.{u}}

include U in
theorem guest_words (vm : V ∈ M) (wm : omega ∈ M) (ym : Y ∈ M)
    (cm : C ∈ M) (hm : H ∈ M) (c : Injects Y V C) (h : IsFunc (prod Y Y) Y H) :
    ∃ T ∈ M, ∀ n ∈ omega, ∀ x y i j z, pair x i ∈ C → pair y j ∈ C →
      pair (pair x y) z ∈ H → (PlaceAt n i j ∈ T ↔ n ∈ z) := by
  let T := relation omega (prod V V) (fun n p => ∃ x ∈ Y, ∃ y ∈ Y, ∃ i ∈ V, ∃ j ∈ V,
    p = pair i j ∧ pair x i ∈ C ∧ pair y j ∈ C ∧ ∃ z ∈ Y, pair (pair x y) z ∈ H ∧ n ∈ z)
  have p := U.prod vm vm
  have a := ((two cm hm).cons ym).cons vm
  have b := (a.cons p).cons wm
  have tm : T ∈ M := relation_mem U wm p a (by space_def U b)
  refine ⟨_,tm,?_⟩
  intro n l x y i j z d e f
  obtain ⟨t,r⟩ := pair_mem_prod.mp (c.1.1 d)
  obtain ⟨s,q⟩ := pair_mem_prod.mp (c.1.1 e)
  constructor
  · intro u
    obtain ⟨_,_,_,_,_,_,_,_,_,_,w,k,l,_,_,g,o⟩ := rel_mem.mp u
    obtain ⟨rfl,rfl⟩ := pair_inj.mp w
    obtain rfl := c.2 _ _ _ k d
    obtain rfl := c.2 _ _ _ l e
    exact func_single h g f ▸ o
  exact fun u => rel_mem.mpr ⟨l,pair_mem_prod.mpr ⟨r,q⟩,x,t,y,s,i,r,j,q,rfl,d,e,z,
    (pair_mem_prod.mp (h.1 f)).2,f,u⟩

theorem word_match (y : Pow M omega Y) {D} (h : IsFunc (prod Y Y) Y H)
    (d : IsFunc (prod Y Y) Y D) {x z u v} (a : x ∈ Y) (b : z ∈ Y)
    (e : u ∈ Y) (f : v ∈ Y) (m : ∀ s t, pair (pair x z) s ∈ H → pair (pair u v) t ∈ D →
      ∀ n ∈ omega, n ∈ s ↔ n ∈ t) :
    ∀ r, pair (pair x z) r ∈ H ↔ pair (pair u v) r ∈ D := by
  obtain ⟨s,l,_⟩ := h.2 _ (pair_mem_prod.mpr ⟨a,b⟩)
  obtain ⟨t,k,_⟩ := d.2 _ (pair_mem_prod.mpr ⟨e,f⟩)
  have p := ((y.2 _).mp (pair_mem_prod.mp (h.1 l)).2).2
  have q := ((y.2 _).mp (pair_mem_prod.mp (d.1 k)).2).2
  have o := m s t l k
  have eq : s = t := ZFSet.ext fun _ => ⟨fun i => (o _ (p i)).mp i,fun i => (o _ (q i)).mpr i⟩
  subst t
  exact fun _ => ⟨fun a => func_single h l a ▸ k,fun b => func_single d k b ▸ l⟩

end IU1634.Internal
