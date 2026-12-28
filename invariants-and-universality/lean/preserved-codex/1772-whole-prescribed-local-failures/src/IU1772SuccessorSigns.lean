import IU1772SuccessorDecide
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

theorem fixed_edge (hp : v₀ ∈ C₁) (hz : z ∈ a) (hw : w ∈ a)
    (dec : Decided C₁ O₁ F b v₀) (sign : pair z w ∈ f ↔ Hit C₁ O₁ F b v₀) :
    Agree C₁ O₁ F b H₁ (pair z w) v₀ := by
  have cp := (pair_mem_prod.mp (bounded d (im := J₀) hp)).1
  let s : (Q₁).Conditions := ⟨_,hp⟩
  by_cases h : pair z w ∈ f
  · obtain ⟨q,k⟩ := pair_mem_prod.mp cp
    obtain ⟨sub,m,_,l,_⟩ := (first_iff hy).mp k
    have x := pair_mem_prod.mpr ⟨sub hz,sub hw⟩
    have e := (host_bit W x cp (W.down P.carrier_mem q) m l).mpr h
    have y : pair (pair z w) v₀ ∈ H₁ := rel_pair.mpr ⟨x,hp,split_iff.mpr
      ⟨W.down (A₀).carrier_mem cp,W.down (short_ground d) (pair_mem_prod.mp (bounded d (im := J₀) hp)).2,e⟩⟩
    exact yes_agree (P := Q₁) (p := s) (hit_yes (P := Q₁) (s := s) (sign.mp h)) (pos_yes y)
  exact neg_agree (P := Q₁) (p := s) (dec.resolve_left (fun k => h (sign.mpr k)))
    (negative_pull d hp (host_negative W P hn ht hy cp hz hw h))

theorem compare_edges (hp : v₀ ∈ C₁)
    (hx : x ∈ t) (hv : y ∈ t) (hz : z ∈ a) (hw : w ∈ a) (eq : x = y ↔ z = w)
    (dec : Decided C₁ O₁ F₁ (pair x y) v₀)
    (sign : pair z w ∈ f ↔ Hit C₁ O₁ F₁ (pair x y) v₀) :
    Two M C₁ O₁ F₁ H₁ t v₀ (image x z) (image y w) ∧
    Two M C₁ O₁ F₁ H₁ t v₀ (image y w) (image x z) := by
  have cp := (pair_mem_prod.mp (bounded d (im := J₀) hp)).1
  obtain ⟨sub,_,_,_,graph⟩ := (first_iff hy).mp (pair_mem_prod.mp cp).2
  have sym {q} : Hit C₁ O₁ F₁ (pair x y) q ↔ Hit C₁ O₁ F₁ (pair y x) q :=
    exists_congr fun _ => and_congr_right fun h => and_congr_right fun _ =>
      (guest_bit W ht hx hv h).trans (bit_sym.trans (guest_bit W ht hv hx h).symm)
  have flip : Decided C₁ O₁ F₁ (pair y x) v₀ := by
    rcases dec with pos|neg
    · exact .inl (sym.mp pos)
    exact .inr (fun u hu l h => neg _ hu l (sym.mpr h))
  have bit : pair w z ∈ f ↔ pair z w ∈ f := ⟨graph.2.2 _ hw _ hz,graph.2.2 _ hz _ hw⟩
  exact ⟨(two_images W ht hx hv (sub hz) (sub hw)).mpr
    ⟨eq,fixed_edge W P hn ht hy d je hp hz hw dec sign⟩,
    (two_images W ht hv hx (sub hw) (sub hz)).mpr
      ⟨eq_comm.trans (eq.trans eq_comm),
        fixed_edge W P hn ht hy d je hp hw hz flip (bit.trans (sign.trans sym))⟩⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Successor
end
