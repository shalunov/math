import IU1772SuccessorLift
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

def openGraph (t A : ZFSet.{u}) := pairSep (fun x y => x ≠ y ∧ pair x y ∈ A) t t

theorem open_mem (W : Space N) (tm : t ∈ N) (am : A ∈ N) : openGraph t A ∈ N :=
  relation W tm tm (two am tm) _
    ((Test.eq Slot.new.up Slot.new).not.and (Test.edge W Slot.new.up Slot.new
      (parameter (two am tm) 0).up.up))

theorem open_simple (sym : ∀ x ∈ t, ∀ y ∈ t, pair x y ∈ A ↔ pair y x ∈ A) :
    Simple t (openGraph t A) := by
  refine ⟨fun _ p => mem_prod.mp (rel_sub p),?_⟩
  intro x hx
  refine ⟨fun h => (rel_pair.mp h).2.2.1 rfl,?_⟩
  intro y hy
  rw [openGraph,rel_pair,rel_pair,and_iff_right hx,and_iff_right hy,and_iff_right hy,and_iff_right hx]
  exact and_congr ne_comm (sym _ hx _ hy)

theorem open_embed (h : Injects t t E)
    (g : ∀ x y z w, pair x z ∈ E → pair y w ∈ E → (pair x y ∈ A ↔ pair z w ∈ H)) :
    Relative.Induced N t (openGraph t A) t (openGraph t H) E := by
  refine ⟨h,?_⟩
  intro x hx y hy z hz w hw a b
  have eq : x = y ↔ z = w := by
    constructor
    · rintro rfl
      exact (h.1.2 _ hx).unique a b
    rintro rfl
    exact h.2 _ _ _ a b
  rw [openGraph,openGraph,rel_pair,rel_pair,and_iff_right hx,and_iff_right hy,
    and_iff_right hz,and_iff_right hw]
  exact and_congr (not_congr eq) (g _ _ _ _ a b)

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

omit jk je in
theorem host_name (B : GroundZF M) :
    ∃ H : Code Q₃, ReadsTable Q₃ (pull M (prod t t) C₃ (host M t P.carrier)) H := by
  have m := d₁.space.prod d₁.tm d₁.tm
  exact reify Q₃ B m (pull_mem d₁.space m (Q₃).carrier_mem
    (host_mem d₁.space d₁.tm P.carrier_mem)) rel_sub

omit jk in
theorem host_equal {A : Code Q₃} {B : Code Q₁}
    (a : ReadsTable Q₃ (pull M (prod t t) C₃ (host M t P.carrier)) A)
    (b : ReadsTable Q₁ H₁ B)
    {G : Set (Q₃).Conditions} (gen : Generic Q₃ G) :
    A.get G = B.get (Prefix.trace Q₁ Q₃ G) := by
  have g := Prefix.generic d₁ J₀ (fun _ k => k) d₁.ord (d₁.ord.sub je)
    (fun _ => d₁.ord.1 _ je _) gen
  apply ZFSet.ext
  intro x
  rw [a gen,b g]
  by_cases m : x ∈ prod t t
  · rw [transported d₁ m,transported d₁ m,same_base d₁ je gen]
  exact iff_of_false (fun ⟨_,_,k⟩ => m (rel_pair.mp k).1) (fun ⟨_,_,k⟩ => m (rel_pair.mp k).1)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Successor
end
