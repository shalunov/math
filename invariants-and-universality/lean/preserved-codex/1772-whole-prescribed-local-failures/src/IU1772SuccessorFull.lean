import IU1772SuccessorTotal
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
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P : InternalForcing M}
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

local notation "Q₃" => Prefix.stage d₁ (Iteration.em d₁)
local notation "C₃" => InternalForcing.carrier Q₃
local notation "O₃" => InternalForcing.orderCode Q₃


def sliced (G : Set (Q₃).Conditions) :=
  via N₂ Q₂ L₂ (Prefix.trace Q₂ Q₃ G)

theorem sliced_generic {G : Set (Q₃).Conditions} (gen : Generic Q₃ G) :
    Generic N₂ (sliced d₁ je jk G) :=
  successor_generic d₁ je jk
    (Prefix.generic d₁ I₁ (fun _ l => l) d₁.ord (successor_ord d₁ je) (after_sub d₁ je) gen)

theorem same_prefix (dn : D ∈ n) {G : Set (Q₃).Conditions} (gen : Generic Q₃ G) :
    (D₂).prefixFilter (sliced d₁ je jk G) = Prefix.trace Q₁ Q₃ G := by
  have s : e ⊆ e := fun _ k => k
  have l : j ⊆ e := fun _ => d₁.ord.1 _ je _
  apply Set.ext
  intro p
  obtain ⟨a,ha,f,_,e⟩ := mem_prod.mp (bounded d₁ p.property)
  have pm : pair a f ∈ C₁ := e ▸ p.property
  have fp := promote d₁ (im := d₁.em) s l pm
  constructor
  · rintro ⟨g,r,⟨q,⟨w,hw,ew⟩,k⟩,er⟩
    rw [er,e] at k
    have v := (support_view d₁ je jk (rel_pair.mp k).1).mp k
    have m : pair a (f ∪ g) ∈ C₃ := (ew.trans v) ▸ w.property
    refine ⟨⟨_,fp⟩,gen.upward hw ?_,e.symm⟩
    unfold InternalForcing.le
    rw [ew,v]
    exact (stage_order d₁ m fp).mpr ⟨P.refl ⟨_,ha⟩,fun _ b => mem_union.mpr (.inl b)⟩
  rintro ⟨w,hw,ew⟩
  have empty := empty_mem d₁.space d₁.tm
  have u : pair (pair a f) ∅ ∈ X₂ := (D₂).carrier.mpr
    ⟨pm,short_iff.mpr ⟨fun _ k => (notMem_empty _ k).elim,empty,SmallIn.empty empty
      (d₁.reg.1.1.sub dn) dn⟩,fun _ _ k => (notMem_empty _ k).elim⟩
  have q := promote d₁ (im := I₁) (after_sub d₁ je) (fun _ => mem_insert_of_mem _) pm
  refine ⟨∅,⟨_,u⟩,⟨⟨_,q⟩,⟨w,hw,ew.trans e⟩,?_⟩,by rw [e]⟩
  exact (support_view d₁ je jk u).mpr (congrArg (pair a) (ZFSet.ext fun _ => by simp only [mem_union,notMem_empty,or_false]))

omit jk in
theorem same_base {G : Set (Q₃).Conditions} (gen : Generic Q₃ G) :
    baseFilter P Q₁ (Prefix.trace Q₁ Q₃ G) = baseFilter P Q₃ G := by
  apply Set.ext
  intro p
  constructor
  · rintro ⟨q,⟨r,hr,l⟩,f,e⟩
    exact ⟨r,hr,f,l.trans e⟩
  rintro ⟨r,hr,f,er⟩
  have m : pair p.val f ∈ C₃ := er ▸ r.property
  have l : j ⊆ e := fun _ => d₁.ord.1 _ je _
  obtain ⟨z,h,_⟩ := reduction d₁ J₀ (fun _ k => k) d₁.ord (d₁.ord.sub je) l m
  have y := promote d₁ (im := d₁.em) (fun _ k => k) l z
  exact ⟨⟨_,z⟩,⟨⟨_,y⟩,gen.upward hr (by unfold InternalForcing.le; rw [er]; exact h),rfl⟩,_,rfl⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Successor
end
