import IU1772SuccessorFull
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


theorem lifted_marks (B : GroundZF M) {Z : Code N₂} (rd : ReadsTable N₂ (D₂).TagEvents Z) :
    ∃ T : Code Q₃, ∀ G : Set (Q₃).Conditions, Generic Q₃ G → T.get G = Z.get (sliced d₁ je jk G) := by
  have W := d₁.space
  have v := (two (D₂).tagEvents_mem (flat_mem W (N₂).carrier_mem (Q₂).carrier_mem)).cons
    (N₂).carrier_mem
  let Y := pairSep (fun a p => ∃ r ∈ X₂, pair a r ∈ (D₂).TagEvents ∧ pair r p ∈ L₂)
    (letters t) C₃
  have m := letters_mem W d₁.tm
  have ym : Y ∈ M := relation W m (Q₃).carrier_mem v _
    (Test.someIn W (parameter v 0).up.up
      ((Test.edge W Slot.new.up.up Slot.new (parameter v 1).up.up.up).and
        (Test.edge W Slot.new Slot.new.up (parameter v 2).up.up.up)))
  obtain ⟨T,k⟩ := reify Q₃ B m ym rel_sub
  refine ⟨T,?_⟩
  intro G gen
  apply ZFSet.ext
  intro a
  rw [k gen,rd (sliced_generic d₁ je jk gen)]
  constructor
  · rintro ⟨p,hp,y⟩
    obtain ⟨_,_,r,rm,u,w⟩ := rel_pair.mp y
    exact ⟨⟨_,rm⟩,⟨⟨_,(rel_pair.mp w).2.1⟩,⟨p,hp,rfl⟩,w⟩,u⟩
  rintro ⟨r,⟨q,⟨p,hp,eq⟩,l⟩,b⟩
  exact ⟨p,hp,rel_pair.mpr ⟨(pair_mem_prod.mp ((D₂).tagEvents_sub b)).1,p.property,
    _,r.property,b,by rw [eq]; exact l⟩⟩

omit jk in
theorem lifted_request (B : GroundZF M) (km : K ∈ M) {Ng : Code Q₁} (rd : ReadsTable Q₁ F₁ Ng) :
    ∃ T : Code Q₃, ReadsTable Q₃ F₁ T ∧
      ∀ G : Set (Q₃).Conditions, Generic Q₃ G →
        T.get G = Ng.get (Prefix.trace Q₁ Q₃ G) := by
  have W := d₁.space
  have l : j ⊆ e := fun _ => d₁.ord.1 _ je _
  have sub : F₁ ⊆ prod (prod t t) C₃ := by
    intro z p
    obtain ⟨a,h,b,q,rfl⟩ := mem_prod.mp (rel_sub p)
    obtain ⟨c,_,f,_,rfl⟩ := mem_prod.mp (bounded d₁ q)
    exact pair_mem_prod.mpr ⟨h,promote d₁ (fun _ k => k) l q⟩
  obtain ⟨T,k⟩ := reify Q₃ B (W.prod d₁.tm d₁.tm) (guest_mem W d₁.tm (Q₁).carrier_mem km) sub
  refine ⟨T,k,?_⟩
  intro G gen
  apply ZFSet.ext
  intro a
  have g := Prefix.generic d₁ J₀ (fun _ k => k) d₁.ord (d₁.ord.sub je) l gen
  rw [k gen,rd g]
  constructor
  · rintro ⟨p,hp,y⟩
    exact ⟨⟨_,(rel_pair.mp y).2.1⟩,⟨_,hp,rfl⟩,y⟩
  rintro ⟨r,⟨p,hp,eq⟩,b⟩
  exact ⟨p,hp,by rw [eq]; exact b⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Successor
end
