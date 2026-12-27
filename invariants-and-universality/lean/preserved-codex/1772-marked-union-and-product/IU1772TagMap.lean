import IU1772TagUnion
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4600000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}

/-- The domain contains precisely the vertices which received images. -/
def imageDomain (t A : ZFSet.{u}) :=
  ZFSet.sep (fun x => ∃ z ∈ t, image x z ∈ A) t

theorem domain_iff : x ∈ imageDomain t A ↔ x ∈ t ∧ ∃ z ∈ t, image x z ∈ A := mem_sep

theorem image_sets (W : Space M) (ht : t ∈ M) (ha : A ∈ M) :
    imageDomain t A ∈ M ∧ part t t A ∈ M := by
  have v := two ht ha
  exact ⟨sep_mem W ht v _ (Test.someIn W (parameter v 0)
    (Test.edge W input.up Slot.new (parameter v 1).up)),inter_mem W ha (W.prod ht ht)⟩

/-- The graph of the image map is the literal intersection of the
mark set with t × t. The two relations below are on the original labels. -/
def InducedPartial (t A R H : ZFSet.{u}) :=
  Injects (imageDomain t A) t (part t t A) ∧
  (∀ x z, pair x z ∈ part t t A → x ∈ z) ∧
  ∀ x y z w, pair x z ∈ part t t A → pair y w ∈ part t t A →
    (pair x y ∈ R ↔ pair z w ∈ H) ∧ (pair x y ∉ R ↔ pair z w ∉ H)

namespace Inputs
variable (d : Inputs P n t j U F H)
    {G : Set d.next.Conditions} (hG : Generic d.next G)
include d hG

theorem image_injection (read : ∀ a, a ∈ A ↔ d.Marks G a) :
    Injects (imageDomain t A) t (part t t A) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro v hv
    obtain ⟨x,hx,z,hz,rfl⟩ := mem_prod.mp (mem_inter.mp hv).2
    exact pair_mem_prod.mpr ⟨domain_iff.mpr ⟨hx,z,hz,(mem_inter.mp hv).1⟩,hz⟩
  · intro x hx
    obtain ⟨m,z,hz,k⟩ := domain_iff.mp hx
    refine ⟨z,part_pair.mpr ⟨k,m,hz⟩,?_⟩
    intro w e
    obtain ⟨l,_,hw⟩ := part_pair.mp e
    exact (d.image_pair hG m m hw hz ((read _).mp l) ((read _).mp k)).1.mp rfl
  · intro x y z h k
    exact d.unique_source hG ((read _).mp (part_pair.mp h).1) ((read _).mp (part_pair.mp k).1)

theorem induced_partial (read : ∀ a, a ∈ A ↔ d.Marks G a) {R Z : Code P}
    (rg : ReadsTable P F R) (rh : ReadsTable P H Z) :
    InducedPartial t A (R.get (d.prefixFilter G)) (Z.get (d.prefixFilter G)) := by
  refine ⟨d.image_injection hG read,?_,?_⟩
  · intro x z e
    obtain ⟨k,hx,hz⟩ := part_pair.mp e
    have m := (read _).mp k
    exact (d.image_pair hG hx hx hz hz m m).2
  · intro x y z w e l
    obtain ⟨k,hx,hz⟩ := part_pair.mp e
    obtain ⟨m,hy,hw⟩ := part_pair.mp l
    obtain ⟨p,hp,_,two'⟩ := d.common_prefix hG ((read _).mp k) ((read _).mp m)
    have edge := ((pair_read d.space d.vertices hx hy hz hw (d.generic hG)
      d.guest d.host rg rh).mp ⟨p,hp,two'⟩).2
    exact ⟨edge,not_congr edge⟩

omit hG in
theorem marked_union (B : GroundZF M) (hd : D ∈ M) (dn : D ∈ n)
    (hi : i ∈ D) (reg : Regular M n) :
    d.TagEvents ∈ M ∧ d.TagEvents ⊆ prod (letters t) d.next.carrier ∧
    (∀ z ∈ t, d.markedAt z ∈ M ∧ d.markedAt z ⊆ d.next.carrier ∧
      ∀ r : d.next.Conditions, ∃ s, d.next.le s r ∧ s.val ∈ d.markedAt z) ∧
    ∃ A : Code d.next, ReadsTable d.next d.TagEvents A ∧
      ∀ G : Set d.next.Conditions, Generic d.next G →
        Generic P (d.prefixFilter G) ∧
        (∀ a, a ∈ A.get G ↔ ∃ r ∈ G, ∃ p f, r.val = pair p f ∧ pair j a ∈ f) ∧
        TargetPartition t (A.get G) ∧
        imageDomain t (A.get G) ∈ extension d.next G ∧
        part t t (A.get G) ∈ extension d.next G ∧
        (∀ x z, pair x z ∈ part t t (A.get G) →
          ∃ p ∈ d.prefixFilter G, One M P.carrier P.orderCode U t p.val (image x z)) ∧
        ∀ R Z : Code P, ReadsTable P F R → ReadsTable P H Z →
          InducedPartial t (A.get G) (R.get (d.prefixFilter G)) (Z.get (d.prefixFilter G)) := by
  obtain ⟨Z,r,h⟩ := d.tag_name B
  refine ⟨d.tagEvents_mem,d.tagEvents_sub,fun _ hz => d.target_dense hd dn hi reg hz,Z,r,?_⟩
  intro G g
  have read := h G g
  have ht : t ∈ extension d.next G := by
    have k := (Code.old B d.next d.vertices).mem G
    rwa [Code.old_get B d.vertices g] at k
  obtain ⟨dom,graph⟩ := image_sets (generic_space B g) ht (Z.mem G)
  refine ⟨d.generic g,read,d.partition g hd dn hi reg read,dom,graph,?_,
    fun _ _ rg rh => d.induced_partial g read rg rh⟩
  intro x z e
  have m := (read _).mp (part_pair.mp e).1
  obtain ⟨p,hp,l,_⟩ := d.common_prefix g m m
  exact ⟨p,hp,l⟩

end Inputs

end MixedBV.Ground.Relative.Native.Signed
end
