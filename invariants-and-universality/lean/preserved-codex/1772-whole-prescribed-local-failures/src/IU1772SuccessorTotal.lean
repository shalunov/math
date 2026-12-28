import IU1772SuccessorBound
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

local notation "b₀" => pair p (pair a f)
local notation "v₀" => pair b₀ u
local notation "L₀" => lifted W P Q₀ n t


theorem all_marked (B : GroundZF M) (hd : D ∈ M) (dn : D ∈ n) (hi : i ∈ D)
    (ot : OrdinalSet t) (pos : Positions M n t X) (idx : Indexed M C₁) (closed : ClosedAt Q₁ n)
    (N : Code P) (eq : U₁ = pull M (prod t t) C₁ (L₀ (heights P B ht N)))
    {G : Set (N₂).Conditions} (gen : Generic N₂ G)
    {Z : Code N₂} (rd : ReadsTable N₂ (D₂).TagEvents Z)
    (succ : let G₁ := (D₂).prefixFilter G
            let Gp := front W P Q₀ (baseFilter A₀ Q₁ G₁)
            Successors (extension P Gp) t (N.get Gp)) :
    imageDomain t (Z.get G) = t := by
  let G₁ := (D₂).prefixFilter G
  let Gp := front W P Q₀ (baseFilter A₀ Q₁ G₁)
  have gp : Generic P Gp := front_generic W P Q₀ (base_generic d
    (fun _ => d.ord.1 _ je _) (d.ord.sub je) ((D₂).generic gen))
  apply ZFSet.ext
  intro x
  refine ⟨fun k => (domain_iff.mp k).1,?_⟩
  intro hx
  by_contra no
  obtain ⟨p,hp,a,am,s,k,l⟩ := miss_bound W P hn ht hy d je jk hd dn hi idx closed eq gen rd hx no
  have neg : NarrowTraces M (extension P Gp) n t (N.get Gp) x :=
    ⟨a,am,s,k,bound_traces P ht B N gp hp l⟩
  exact exclude_rising W hn d.reg.1 ot neg (rising W ht ot hn d.reg.1.1 pos succ hx)

theorem full_map (B : GroundZF M) (hd : D ∈ M) (dn : D ∈ n) (hi : i ∈ D)
    (ot : OrdinalSet t) (pos : Positions M n t X) (idx : Indexed M C₁) (closed : ClosedAt Q₁ n)
    (N : Code P) (eq : U₁ = pull M (prod t t) C₁ (L₀ (heights P B ht N)))
    (succ : ∀ G : Set P.Conditions, Generic P G → Successors (extension P G) t (N.get G))
    {Ng Nh : Code Q₁} (g : ReadsTable Q₁ F₁ Ng) (h : ReadsTable Q₁ H₁ Nh) :
    ∃ Z A : Code N₂, ReadsTable N₂ (D₂).TagEvents Z ∧
      ∀ G : Set (N₂).Conditions, Generic N₂ G →
        let G₁ := (D₂).prefixFilter G
        Generic Q₁ G₁ ∧ TargetPartition t (Z.get G) ∧
          imageDomain t (Z.get G) = t ∧ A.get G = part t t (Z.get G) ∧
          Injects t t (A.get G) ∧
          ∀ x y z w, pair x z ∈ A.get G → pair y w ∈ A.get G →
            (pair x y ∈ Ng.get G₁ ↔ pair z w ∈ Nh.get G₁) ∧
            (pair x y ∉ Ng.get G₁ ↔ pair z w ∉ Nh.get G₁) := by
  obtain ⟨_,_,_,Z,r,l⟩ := (D₂).marked_union B hd dn hi d.reg
  obtain ⟨A,a⟩ := map_name N₂ B ht Z
  refine ⟨Z,A,r,?_⟩
  intro G gen G₁
  obtain ⟨gp,_,p,_,_,_,u⟩ := l G gen
  have prep := front_generic W P Q₀ (base_generic d
    (fun _ => d.ord.1 _ je _) (d.ord.sub je) gp)
  have e := all_marked W P hn ht hy d je jk B hd dn hi ot pos idx closed N eq gen r (succ _ prep)
  obtain ⟨f,_,b⟩ := u Ng Nh g h
  rw [e] at f
  exact ⟨gp,p,e,a _ gen,by rw [a _ gen]; exact f,by rw [a _ gen]; exact b⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Successor
end
