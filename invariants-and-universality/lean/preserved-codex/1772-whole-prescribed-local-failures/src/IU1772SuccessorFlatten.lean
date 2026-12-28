import IU1772SuccessorGeneric
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Successor
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable (d₁ : Iteration P n t e R B₀ V Γ)
include d₁
variable (je : j ∈ e) (jk : pair j K ∈ B₀)
local notation "J₀" => Space.down (Iteration.space d₁) (Iteration.em d₁) je
local notation "Q₁" => Prefix.stage d₁ J₀
local notation "C₁" => InternalForcing.carrier Q₁
local notation "O₁" => InternalForcing.orderCode Q₁
local notation "F₁" => guest M t C₁ K
local notation "H₁" => pull M (prod t t) C₁ (host M t P.carrier)
local notation "U₁" => wire M (prod t t) C₁ R j
local notation "I₁" => insert_mem (Iteration.space d₁) J₀ J₀
local notation "Q₂" => Prefix.stage d₁ I₁
local notation "C₂" => InternalForcing.carrier Q₂
local notation "O₂" => InternalForcing.orderCode Q₂
local notation "D₂" => inputAt d₁ je jk
local notation "N₂" => Inputs.next D₂
local notation "X₂" => InternalForcing.carrier N₂
local notation "Y₂" => InternalForcing.orderCode N₂
include je jk
local notation "L₂" => flat M X₂ C₂

theorem support_view (p : pair (pair a f) g ∈ X₂) :
    pair (pair (pair a f) g) q ∈ L₂ ↔ q = pair a (f ∪ g) := by
  obtain ⟨l,r,_⟩ := (D₂).carrier.mp p
  have b := pair_mem_prod.mp (bounded d₁ l)
  have m : Flatten M (pair (pair a f) g) q ↔ q = pair a (f ∪ g) := by
    rw [Flatten,split_iff,split_iff,and_iff_right (d₁.space.down (Q₁).carrier_mem l),
      and_iff_right (short_iff.mp r).2.1,and_iff_right (P.down P.carrier_mem b.1),
      and_iff_right (short_iff.mp b.2).2.1]
  rw [flat,rel_pair,m,and_iff_right p]
  exact ⟨And.right,fun eq => ⟨eq.symm ▸ (packed d₁ je jk p).1,eq⟩⟩

theorem fields (p : x ∈ X₂) :
    ∃ a f g, x = pair (pair a f) g := by
  obtain ⟨b,m,g,_,rfl,_⟩ := mem_pairSep.mp p
  obtain ⟨a,_,f,_,rfl⟩ := mem_prod.mp (bounded d₁ m)
  exact ⟨a,f,g,rfl⟩

theorem flatten_order (p : pair x a ∈ L₂) (q : pair y b ∈ L₂) :
    pair x y ∈ Y₂ ↔ pair a b ∈ O₂ := by
  have m := (rel_pair.mp p).1
  have l := (rel_pair.mp q).1
  obtain ⟨u,f,g,rfl⟩ := fields d₁ je jk m
  obtain ⟨v,r,s,rfl⟩ := fields d₁ je jk l
  rw [(support_view d₁ je jk m).mp p,(support_view d₁ je jk l).mp q]
  obtain ⟨pu,fu,gu⟩ := packed d₁ je jk m
  obtain ⟨pv,rv,sv⟩ := packed d₁ je jk l
  rw [(D₂).order m l,stage_order d₁ ((D₂).carrier.mp m).1 ((D₂).carrier.mp l).1,stage_order d₁ pu pv]
  constructor
  · rintro ⟨⟨a,h⟩,k⟩
    exact ⟨a,fun _ p => mem_union.mpr ((mem_union.mp p).imp (fun b => h b) (fun b => k b))⟩
  rintro ⟨a,h⟩
  refine ⟨⟨a,?_⟩,?_⟩
  · rw [← rv,← fu]
    exact trim_mono h
  rw [← sv,← gu]
  exact trim_mono h

theorem successor_generic {G : Set (Q₂).Conditions} (gen : Generic Q₂ G) :
    Generic N₂ (via N₂ Q₂ L₂ G) := by
  refine via_generic d₁.space _ _ (flat_mem d₁.space (N₂).carrier_mem (Q₂).carrier_mem)
    ?_ ?_ (fun p q => flatten_order d₁ je jk p q) gen
  · intro p
    obtain ⟨a,f,g,eq⟩ := fields d₁ je jk p.property
    have m : pair (pair a f) g ∈ X₂ := eq ▸ p.property
    refine ⟨⟨_,(packed d₁ je jk m).1⟩,?_⟩
    rw [eq]
    exact (support_view d₁ je jk m).mpr rfl
  intro q
  obtain ⟨a,_,f,_,eq⟩ := mem_prod.mp (bounded d₁ q.property)
  have m : pair a f ∈ C₂ := eq ▸ q.property
  obtain ⟨x,v⟩ := unpacked d₁ je jk m
  refine ⟨⟨_,x⟩,?_⟩
  rw [eq]
  apply (support_view d₁ je jk x).mpr
  rw [v]

end MixedBV.Ground.Relative.Native.Signed.Fusion.Successor
end
