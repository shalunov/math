import IU1772Truth
/-! Exact pairs and edges in the transitive extension. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1350000
noncomputable section
universe u
namespace MixedBV.Ground
open IUActualGroundForcing
variable {P : Type u} [Preorder P]

open EastonGround EastonBV EastonBV.Name
local notation "B" => PosetRO P
local notation "N" => Name B
namespace Stage
variable (S : Stage P)
variable {S} {G : Set S.forcing.Conditions} {x y : Name (PosetRO P)} {X Y : ZFSet.{u}}
  (hM : ModelsGround S.M) (hG : Generic S.forcing G)
local notation "Ext" => extension S.forcing G
open Internal

def twins (S : Stage P) (a b : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.prod {a,b} S.forcing.carrier

theorem twins_entry (a b z : ZFSet.{u}) (p : P) :
    S.Entry (S.twins a b) z p ↔ z = a ∨ z = b := by
  rw [Entry,twins,ZFSet.pair_mem_prod,ZFSet.mem_pair]
  exact and_iff_left (S.code.tag_mem p)

theorem twins_hereditary {a b : ZFSet.{u}} (ha : HereditaryName S.forcing a)
    (hb : HereditaryName S.forcing b) : HereditaryName S.forcing (S.twins a b) := by
  rw [hereditaryName_iff]
  intro z hz
  obtain ⟨w,hw,p,hp,rfl⟩ := ZFSet.mem_prod.mp hz
  refine ⟨w,⟨p,hp⟩,rfl,?_⟩
  rcases ZFSet.mem_pair.mp hw with rfl|rfl
  · exact ha
  · exact hb

include hG in
theorem twins_val (a b : ZFSet.{u}) :
    val S.forcing G (S.twins a b) = ({val S.forcing G a,val S.forcing G b} : ZFSet.{u}) := by
  apply ZFSet.ext
  intro z
  rw [mem_val,ZFSet.mem_pair]
  constructor
  · rintro ⟨x,p,h,_,rfl⟩
    rcases ZFSet.mem_pair.mp (ZFSet.pair_mem_prod.mp h).1 with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · obtain ⟨p,hp⟩ := hG.nonempty
    rintro (rfl|rfl)
    · exact ⟨a,p,ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_pair.mpr (.inl rfl),p.property⟩,hp,rfl⟩
    · exact ⟨b,p,ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_pair.mpr (.inr rfl),p.property⟩,hp,rfl⟩

theorem twins_eq (S : Stage P) (a b : ZFSet.{u}) :
    beq (S.decode (S.twins a b)) (doubleton (S.decode a) (S.decode b)) = ⊤ := by
  apply top_unique
  apply ext_le
  · intro w
    rw [top_inf_eq,mem_doubleton_read]
    intro p hp
    have h := (S.mem_decode _ _ _).mp ((condition_le_iff _ _).mpr hp)
    apply (condition_le_iff _ _).mp
    apply dense_le
    intro q hq
    obtain ⟨s,hs,z,t,he,_,e⟩ := h q hq
    rcases (twins_entry _ _ _ _).mp he with rfl|rfl
    · exact ⟨s,hs,e.trans le_sup_left⟩
    · exact ⟨s,hs,e.trans le_sup_right⟩
  · intro w
    rw [top_inf_eq,mem_doubleton_read]
    apply sup_le
    · intro p hp
      apply (condition_le_iff _ _).mp
      exact (S.mem_decode _ _ _).mpr fun q hq => ⟨q,le_rfl,a,q,
        (twins_entry _ _ _ _).mpr (Or.inl rfl),le_rfl,
        (condition_mono hq).trans ((condition_le_iff _ _).mpr hp)⟩
    · intro p hp
      apply (condition_le_iff _ _).mp
      exact (S.mem_decode _ _ _).mpr fun q hq => ⟨q,le_rfl,b,q,
        (twins_entry _ _ _ _).mpr (Or.inr rfl),le_rfl,
        (condition_mono hq).trans ((condition_le_iff _ _).mpr hp)⟩

include hM in
theorem rep_double (hx : Represents hG x X) (hy : Represents hG y Y) :
    Represents hG (doubleton x y) ({X,Y} : ZFSet.{u}) := by
  obtain ⟨a,ha,ha',ex,rfl⟩ := hx
  obtain ⟨b,hb,hb',ey,rfl⟩ := hy
  have base := (hM.checkFragment S.forcing).toGroundBase
  refine ⟨_,base.prod (base.upair ha hb) S.carrier_mem,
    twins_hereditary ha' hb',?_,twins_val hG a b⟩
  refine (S.generic hG).point.up ?_ ((S.generic hG).point.meet ex ey)
  apply chain (y := doubleton (S.decode a) (S.decode b))
  · exact insertTop_congr inf_le_left (insertTop_congr inf_le_right (same _ _))
  · exact flipEq (le_top.trans (S.twins_eq a b).ge)

include hM in
theorem rep_pair (hx : Represents hG x X) (hy : Represents hG y Y) :
    Represents hG (pair x y) (ZFSet.pair X Y) := by
  have h := rep_double hM hG (rep_double hM hG hx hx) (rep_double hM hG hx hy)
  rw [ZFSet.pair_eq_singleton] at h
  exact rep_congr hG h ((S.generic hG).point.up (pair_eq_doubletons x y).ge (S.generic hG).point.top)

include hM in
theorem edge_iff {D : N} {R : ZFSet.{u}} (hx : Represents hG x X) (hy : Represents hG y Y)
    (h : Represents hG D R) :
    ZFSet.pair X Y ∈ R ↔ (S.generic hG).point.sees (mem (pair x y) D) :=
  rep_mem hM hG (rep_pair hM hG hx hy) h
end Stage
end MixedBV.Ground
end
