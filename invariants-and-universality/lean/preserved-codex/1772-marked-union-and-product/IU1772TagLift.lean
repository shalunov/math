import IU1772TagBack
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

/-! Lift a ground name table first along the prefix projection and
then along the decoded off-selection coordinate. Valuations agree for
every generic, with no identification of different forcing carriers. -/

namespace Inputs
variable (d : Inputs P n t j U F H)
include d

theorem prefix_name (B : GroundZF M) (hx : X ∈ M) (hk : K ∈ M)
    (sub : K ⊆ prod X P.carrier) {Z : Code P} (r : ReadsTable P K Z) :
    ∃ Y : Code d.next, ReadsTable d.next (pull M X d.next.carrier K) Y ∧
      ∀ G : Set d.next.Conditions, Generic d.next G → Y.get G = Z.get (d.prefixFilter G) := by
  have W := d.space
  obtain ⟨Y,l⟩ := reify d.next B hx (pull_mem W hx d.next.carrier_mem hk) rel_sub
  refine ⟨Y,l,?_⟩
  intro G g
  apply ZFSet.ext
  intro a
  rw [l g,r (d.generic g)]
  constructor
  · rintro ⟨s,hs,h⟩
    obtain ⟨p,hp,f,_,e,_⟩ := mem_pairSep.mp s.property
    rw [e] at h
    exact ⟨⟨_,hp⟩,⟨f,s,hs,e⟩,(split_iff.mp (rel_pair.mp h).2.2).2.2⟩
  · rintro ⟨p,⟨f,s,hs,e⟩,k⟩
    have m : pair p.val f ∈ d.next.carrier := e ▸ s.property
    refine ⟨s,hs,rel_pair.mpr ⟨(pair_mem_prod.mp (sub k)).1,s.property,?_⟩⟩
    rw [e]
    exact split_iff.mpr ⟨W.down P.carrier_mem p.property,(short_iff.mp (d.carrier.mp m).2.1).2.1,k⟩
end Inputs

def atSite (X C i L K : ZFSet.{u}) :=
  pairSep (fun a r => ∃ p ∈ L, pair i (pair i p) ∈ r ∧ pair a p ∈ K) X C

theorem atSite_mem (W : Space M) (hx : X ∈ M) (hc : C ∈ M) (hi : i ∈ M)
    (hl : L ∈ M) (hk : K ∈ M) : atSite X C i L K ∈ M := by
  have v := (two hl hk).cons hi
  have s := (parameter v 0).up.up.up
  have ev (ctx : Env M (ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × ZFSet.{u}))
      {u w y} (hu : Slot ctx u) (hw : Slot ctx w) (hy : Slot ctx y) :
      Test ctx (fun z => pair (u z) (pair (u z) (w z)) ∈ y z) := by
    apply ((Test.pairIs W hu.up hw.up Slot.new).and
      (Test.edge W hu.up Slot.new hy.up)).ex.iff_of
    intro z hz
    constructor
    · rintro ⟨a,_,e,h⟩
      dsimp only at e h
      rwa [← e]
    · exact fun h => ⟨_,W.pairing (hu.inside hz) (hw.inside hz),rfl,h⟩
  exact relation W hx hc v _ (Test.someIn W (parameter v 1).up.up
    ((ev _ s Slot.new Slot.new.up).and (Test.edge W Slot.new.up.up Slot.new (parameter v 2).up.up.up)))

section
variable {S : ZFSet.{u}} (b0 : Bank M D U A R) (hs : S ∈ M) (sub : S ⊆ D)
    (hi : i ∈ D) (out : i ∉ S) (P : InternalForcing M)
local notation "B₁" => joined b0 hs sub hi out P

theorem decoded_iff {G : Set (B₁).forcing.Conditions} {p : P.Conditions} :
    p ∈ decoded b0 hs sub hi out P G ↔ ∃ r ∈ G, pair i (pair i p.val) ∈ r.val := by
  constructor
  · rintro ⟨q,⟨r,hr,rfl⟩,k⟩
    exact ⟨r,hr,k ▸ (B₁).read_edge (mem_insert i S) r⟩
  · rintro ⟨r,hr,k⟩
    exact ⟨_,⟨r,hr,rfl⟩,(((B₁).carrier_read.mp r.property).2.1.2 i (mem_insert i S)).unique
      ((B₁).read_edge (mem_insert i S) r) k⟩

theorem site_name (B : GroundZF M) (hx : X ∈ M) (hk : K ∈ M)
    (sk : K ⊆ prod X P.carrier) {Z : Code P} (read : ReadsTable P K Z) :
    ∃ Y : Code (B₁).forcing,
      ReadsTable (B₁).forcing (atSite X (B₁).forcing.carrier i P.carrier K) Y ∧
      ∀ G : Set (B₁).forcing.Conditions, Generic (B₁).forcing G →
        Y.get G = Z.get (decoded b0 hs sub hi out P G) := by
  have W := b0.space
  have m := atSite_mem W hx (B₁).forcing.carrier_mem (W.down b0.dom hi) P.carrier_mem hk
  obtain ⟨Y,l⟩ := reify (B₁).forcing B hx m rel_sub
  refine ⟨Y,l,?_⟩
  intro G g
  apply ZFSet.ext
  intro a
  rw [l g,read (decoded_generic b0 hs sub hi out P g)]
  constructor
  · rintro ⟨r,hr,h⟩
    obtain ⟨p,hp,er,k⟩ := (rel_pair.mp h).2.2
    exact ⟨⟨p,hp⟩,(decoded_iff b0 hs sub hi out P).mpr ⟨r,hr,er⟩,k⟩
  · rintro ⟨p,hp,k⟩
    obtain ⟨r,hr,e⟩ := (decoded_iff b0 hs sub hi out P).mp hp
    exact ⟨r,hr,rel_pair.mpr ⟨(pair_mem_prod.mp (sk k)).1,r.property,_,p.property,e,k⟩⟩

end

end MixedBV.Ground.Relative.Native.Signed
end
