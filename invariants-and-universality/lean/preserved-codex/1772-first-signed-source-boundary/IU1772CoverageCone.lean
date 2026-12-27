import IU1772TagProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}

/-! Source questions in the same successor order. The negative case
is witnessed by a condition of the given filter. -/

def Uses (t j x f : ZFSet.{u}) :=
  ∃ z ∈ t, pair j (image x z) ∈ f

namespace Inputs
variable (d : Inputs P n t j U F H)
include d

def Sources :=
  pairSep (fun x r => ∃ z ∈ t, pair (image x z) r ∈ d.TagEvents) t d.next.carrier

theorem sources_mem : d.Sources ∈ M := by
  have v := two d.vertices d.tagEvents_mem
  exact relation d.space d.vertices d.next.carrier_mem v _
    (Test.someIn d.space (parameter v 0).up.up
      (doubleEdge d.space Slot.new.up.up Slot.new Slot.new.up (parameter v 1).up.up.up))

theorem source_entry (hx : x ∈ t) (m : pair p f ∈ d.next.carrier) :
    pair x (pair p f) ∈ d.Sources ↔ Uses t j x f := by
  refine rel_pair.trans ((and_iff_right hx).trans ((and_iff_right m).trans ?_))
  exact exists_congr fun _ => and_congr_right fun _ => d.tagEvent_iff.trans (and_iff_right m)

theorem source_read {G : Set d.next.Conditions} (hG : Generic d.next G)
    {Z : Code d.next} (hz : ReadsTable d.next d.TagEvents Z) (x : ZFSet.{u}) :
    x ∈ imageDomain t (Z.get G) ↔ ∃ r ∈ G, pair x r.val ∈ d.Sources := by
  rw [domain_iff]
  constructor
  · rintro ⟨hx,z,ht,k⟩
    obtain ⟨r,hr,l⟩ := (hz hG _).mp k
    exact ⟨r,hr,rel_pair.mpr ⟨hx,r.property,_,ht,l⟩⟩
  · rintro ⟨r,hr,h⟩
    obtain ⟨hx,_,z,ht,k⟩ := rel_pair.mp h
    exact ⟨hx,z,ht,(hz hG _).mpr ⟨r,hr,k⟩⟩

theorem source_name (B : GroundZF M) {Z : Code d.next}
    (hz : ReadsTable d.next d.TagEvents Z) :
    ∃ Y : Code d.next, ReadsTable d.next d.Sources Y ∧
      ∀ G, Generic d.next G → Y.get G = imageDomain t (Z.get G) := by
  obtain ⟨Y,h⟩ := reify d.next B d.vertices d.sources_mem rel_sub
  exact ⟨Y,h,fun _ g => ZFSet.ext fun a => (h g _).trans (d.source_read g hz a).symm⟩

theorem missed_iff {G : Set d.next.Conditions} (hG : Generic d.next G)
    {Z : Code d.next} (hz : ReadsTable d.next d.TagEvents Z) (hx : x ∈ t) :
    x ∉ imageDomain t (Z.get G) ↔
      ∃ r ∈ G, ∀ p f, pair p f ∈ d.next.carrier →
        pair (pair p f) r.val ∈ d.next.orderCode → ¬ Uses t j x f := by
  rw [d.source_read hG hz,← neg_read d.space hG d.sources_mem (d.space.down d.vertices hx)]
  refine exists_congr fun r => and_congr_right fun _ => ?_
  constructor
  · intro no p f m le h
    exact no _ m le ⟨_,m,d.next.refl ⟨_,m⟩,(d.source_entry hx m).mpr h⟩
  · rintro no s hs le ⟨v,hv,k,m⟩
    obtain ⟨p,_,f,_,rfl,_⟩ := mem_pairSep.mp hv
    have h := (d.source_entry hx hv).mp m
    obtain ⟨a,_,b,_,rfl,_⟩ := mem_pairSep.mp hs
    obtain ⟨z,l,e⟩ := h
    exact no _ _ hs le ⟨z,l,((d.order hs hv).mp k).2 e⟩

def Fits (p f a : ZFSet.{u}) : Prop :=
  One M P.carrier P.orderCode U t p a ∧
  Two M P.carrier P.orderCode F H t p a a ∧
  ∀ b ∈ letters t, pair j b ∈ f →
    Two M P.carrier P.orderCode F H t p a b ∧ Two M P.carrier P.orderCode F H t p b a

theorem attach (hd : D ∈ M) (dn : D ∈ n) (hi : i ∈ D) (reg : Regular M n)
    (h : pair p f ∈ d.next.carrier) (ha : a ∈ letters t)
    (fit : Fits (P := P) (M := M) (U := U) (F := F) (H := H) (t := t) (j := j) p f a) :
    let g := insert (pair j a) f
    pair p g ∈ d.next.carrier ∧ pair (pair p g) (pair p f) ∈ d.next.orderCode := by
  intro g
  obtain ⟨hp,hf,l⟩ := d.carrier.mp h
  have sm : g ∈ support M n t j := by
    by_cases old : pair j a ∈ f
    · have eq : g = f := ZFSet.ext fun _ => mem_insert_iff.trans
        ⟨fun e => e.elim (fun u => u.symm ▸ old) id,Or.inr⟩
      rwa [eq]
    obtain ⟨sub,m,s⟩ := short_iff.mp hf
    have W := d.space
    have hm := W.pairing d.index (W.down (letters_mem W d.vertices) ha)
    refine short_iff.mpr ⟨?_,insert_mem W hm m,room W hd dn hi d.small reg s hm old⟩
    intro y hy
    rcases mem_insert_iff.mp hy with rfl|e
    · exact pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,ha⟩
    exact sub e
  have mg : pair p g ∈ d.next.carrier := by
    refine d.carrier.mpr ⟨hp,sm,?_⟩
    intro b hb e
    rcases mem_insert_iff.mp e with eq|old
    · rw [(pair_inj.mp eq).2]
      refine ⟨fit.1,?_⟩
      intro c hc k
      rcases mem_insert_iff.mp k with eq'|l'
      · rw [(pair_inj.mp eq').2]
        exact fit.2.1
      exact (fit.2.2 _ hc l').1
    · have z := l b hb old
      refine ⟨z.1,?_⟩
      intro c hc k
      rcases mem_insert_iff.mp k with eq'|l'
      · rw [(pair_inj.mp eq').2]
        exact (fit.2.2 _ hb old).2
      exact z.2 _ hc l'
  exact ⟨mg,(d.order mg h).mpr ⟨P.refl ⟨_,hp⟩,fun _ e => mem_insert_of_mem _ e⟩⟩

end Inputs

end MixedBV.Ground.Relative.Native.Signed
end
