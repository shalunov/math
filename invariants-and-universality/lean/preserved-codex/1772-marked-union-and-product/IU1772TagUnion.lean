import IU1772TagDense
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

/-- For each target the unique first coordinate of its mark is either
the distinguished tag t or one of the actual vertices. -/
def TargetPartition (t A : ZFSet.{u}) : Prop :=
  A ⊆ letters t ∧
  ∀ z ∈ t, (∃! x, pair x z ∈ A) ∧
    (outside t z ∈ A ↔ ¬ ∃ x ∈ t, image x z ∈ A) ∧
    (outside t z ∈ A ∨ ∃! x, x ∈ t ∧ image x z ∈ A)

namespace Inputs
variable (d : Inputs P n t j U F H)
variable {G : Set d.next.Conditions} (hG : Generic d.next G)
include d

theorem marks_letter (h : d.Marks G a) : a ∈ letters t := by
  obtain ⟨r,_,k⟩ := d.marks_iff.mp h
  exact (pair_mem_prod.mp (d.tagEvents_sub k)).1

theorem keep {r s : d.next.Conditions} (e : r.val = pair p f) (m : pair j a ∈ f)
    (le : d.next.le s r) (k : s.val = pair q g) : pair j a ∈ g := by
  have hr : pair p f ∈ d.next.carrier := e ▸ r.property
  have hs : pair q g ∈ d.next.carrier := k ▸ s.property
  unfold InternalForcing.le at le
  rw [k,e] at le
  exact ((d.order hs hr).mp le).2 m

include hG

theorem common_prefix (ha : d.Marks G a) (hb : d.Marks G b) :
    ∃ p ∈ d.prefixFilter G, One M P.carrier P.orderCode U t p.val a ∧
      Two M P.carrier P.orderCode F H t p.val a b := by
  obtain ⟨r,hr,y,g,er,ma⟩ := ha
  obtain ⟨s,hs,z,k,es,mb⟩ := hb
  obtain ⟨u,hu,l,r'⟩ := hG.directed hr hs
  obtain ⟨p,hp,f,_,e,h⟩ := mem_pairSep.mp u.property
  have ua := d.keep er ma l e
  have ub := d.keep es mb r' e
  have v := h a (d.letter_of_entry (p := p) (e ▸ u.property) ua) ua
  exact ⟨⟨p,hp⟩,⟨f,u,hu,e⟩,v.1,v.2 _ (d.letter_of_entry (p := p) (e ▸ u.property) ub) ub⟩

theorem no_collision (hx : x ∈ t) (hz : z ∈ t)
    (h : d.Marks G (image x z)) : ¬ d.Marks G (outside t z) := by
  intro k
  obtain ⟨p,_,_,e⟩ := d.common_prefix hG h k
  exact ((mixed_iff d.space d.vertices hx hz hz).1.mp e) rfl

theorem image_pair (hx : x ∈ t) (hy : y ∈ t) (hz : z ∈ t) (hw : w ∈ t)
    (h : d.Marks G (image x z)) (k : d.Marks G (image y w)) :
    (x = y ↔ z = w) ∧ x ∈ z := by
  obtain ⟨_,_,one,two'⟩ := d.common_prefix hG h k
  exact ⟨((two_images d.space d.vertices hx hy hz hw).mp two').1,
    ((image_iff d.space d.vertices hx hz).mp one).1⟩

theorem unique_source (hx : d.Marks G (pair x z)) (hy : d.Marks G (pair y z)) : x = y := by
  obtain ⟨a,hz⟩ := pair_mem_prod.mp (d.marks_letter hx)
  have b := (pair_mem_prod.mp (d.marks_letter hy)).1
  rcases mem_insert_iff.mp a with rfl|m <;> rcases mem_insert_iff.mp b with rfl|l
  · rfl
  · exact (d.no_collision hG l hz hy hx).elim
  · exact (d.no_collision hG m hz hx hy).elim
  · exact (d.image_pair hG m l hz hz hx hy).1.mpr rfl

theorem partition (hd : D ∈ M) (dn : D ∈ n) (hi : i ∈ D) (reg : Regular M n)
    {A : ZFSet.{u}} (read : ∀ a, a ∈ A ↔ d.Marks G a) : TargetPartition t A := by
  refine ⟨fun a ha => d.marks_letter ((read _).mp ha),?_⟩
  intro z hz
  obtain ⟨x,hx,m⟩ := d.has_target hd dn hi reg hG hz
  have ma := (read _).mpr m
  have uq (y) (hy : pair y z ∈ A) : y = x := d.unique_source hG ((read _).mp hy) m
  refine ⟨⟨x,ma,uq⟩,⟨?_,?_⟩,?_⟩
  · rintro k ⟨y,hy,v⟩
    exact d.no_collision hG hy hz ((read _).mp v) ((read _).mp k)
  · intro h
    rcases mem_insert_iff.mp hx with rfl|l
    · exact ma
    exact (h ⟨x,l,ma⟩).elim
  · rcases mem_insert_iff.mp hx with rfl|l
    · exact .inl ma
    exact .inr ⟨x,⟨l,ma⟩,fun y e => uq _ e.2⟩

end Inputs

end MixedBV.Ground.Relative.Native.Signed
end
