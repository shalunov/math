import IU1772SuccessorHost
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

def openTest (W : Space M) :
    Test (vars M) (fun v => v 0 ∈ v 1 ∧ split M (v 0) fun x y => x ≠ y) :=
  (Test.mem (arg M 0) (arg M 1)).and (splitTest W (arg M 0)
    (fun _ x y => x ≠ y) (Test.eq Slot.new.up Slot.new).not)

theorem open_name {P : InternalForcing M} (B : GroundZF M) (tm : t ∈ M) (A : Code P) :
    ∃ Z : Code P, ∀ G : Set P.Conditions, Generic P G → Z.get G = openGraph t (A.get G) := by
  have W := ground_space P B
  have m := W.prod tm tm
  refine ⟨Code.pick B A A (Code.old B P m) (openTest W).code,?_⟩
  intro G g
  have V₀ := generic_space B g
  have sub := ground_subset_extension P (B.basic.checkFragment P) g
  apply ZFSet.ext
  intro z
  rw [Code.pick_get B A A _ _ g,Code.old_get B m g]
  by_cases hz : z ∈ prod t t
  · obtain ⟨x,l,y,k,rfl⟩ := mem_prod.mp hz
    have p := (two (A.mem G) (A.mem G)).cons (sub (W.down m hz))
    have u : (openTest W).code = (openTest V₀).code := rfl
    rw [and_iff_right hz,u]
    refine ((openTest V₀).sound _ p).trans ?_
    change pair x y ∈ A.get G ∧ split _ (pair x y) (fun a b => a ≠ b) ↔ _
    rw [split_iff,and_iff_right (sub (W.down tm l)),and_iff_right (sub (W.down tm k)),
      openGraph,rel_pair,and_iff_right l,and_iff_right k,and_comm]
  exact iff_of_false (fun k => hz k.1) (fun k => hz (rel_sub k))

variable (W : Space M) (P : InternalForcing M) (hn : n ∈ M) (ht : t ∈ M)
    (hy : Pow M (prod t t) Y)
local notation "Q₀" => firstOrder W hn ht hy
local notation "A₀" => together W P Q₀
local notation "C₀" => InternalForcing.carrier A₀
local notation "O₀" => InternalForcing.orderCode A₀
variable (d : Iteration (together W P (firstOrder W hn ht hy)) n t e R B₀ V Γ) (je : j ∈ e) (jk : pair j K ∈ B₀)
local notation "J₀" => Space.down W (Iteration.em d) je
local notation "Q₁" => Prefix.stage d J₀
local notation "C₁" => InternalForcing.carrier Q₁
local notation "O₁" => InternalForcing.orderCode Q₁
local notation "F₁" => guest M t C₁ K
local notation "H₁" => pull M (prod t t) C₁ (host M t C₀)
local notation "U₁" => wire M (prod t t) C₁ R j
local notation "D₂" => inputAt d je jk
local notation "N₂" => Inputs.next D₂
local notation "X₂" => InternalForcing.carrier N₂
local notation "Y₂" => InternalForcing.orderCode N₂

local notation "Q₃" => Prefix.stage d (Iteration.em d)
local notation "C₃" => InternalForcing.carrier Q₃

theorem host_simple {H : Code Q₃}
    (r : ReadsTable Q₃ (pull M (prod t t) C₃ (host M t C₀)) H)
    {G : Set (Q₃).Conditions} (gen : Generic Q₃ G) :
    Simple t (openGraph t (H.get G)) := by
  have k {x y} (hx : x ∈ t) (hy' : y ∈ t) (l : pair x y ∈ H.get G) : pair y x ∈ H.get G := by
    obtain ⟨q,m,h⟩ := ((r gen _).mp l)
    obtain ⟨b,hb,g,sg,e⟩ := mem_prod.mp (bounded d q.property)
    obtain ⟨p,hp,a,f,hf,rfl⟩ := decompose W P hn ht hy hb
    rw [e] at h
    have b := (split_iff.mp (rel_pair.mp h).2.2).2.2
    obtain ⟨_,am,_,fm,gr⟩ := (first_iff hy).mp hf
    have pm := P.down P.carrier_mem hp
    have bit := (host_bit W (pair_mem_prod.mpr ⟨hx,hy'⟩) hb pm am fm).mp b
    obtain ⟨u,v⟩ := pair_mem_prod.mp (gr.1 bit)
    have l' := pair_mem_prod.mpr ⟨hy',hx⟩
    refine (r gen _).mpr ⟨q,m,rel_pair.mpr ⟨l',q.property,?_⟩⟩
    rw [e]
    exact split_iff.mpr ⟨W.down (A₀).carrier_mem hb,W.down (short_ground d) sg,
      (host_bit W l' hb pm am fm).mpr (gr.2.2 x u y v bit)⟩
  exact open_simple fun _ h _ l => ⟨k h l,k l h⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Successor
end
