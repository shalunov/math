import IU1772SuccessorSigns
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

theorem add_image (hd : D ∈ M) (dn : D ∈ n) (hi : i ∈ D)
    (eq : U₁ = pull M (prod t t) C₁ (L₀ T))
    (hx : x ∈ t) (m : pair v₀ g ∈ X₂)
    (miss : ¬ Uses t j x g) (cover : ContainsTargets t j g a)
    (dec : Decides C₁ O₁ F₁ t j x v₀ g)
    (hq : q ∈ P.carrier) (le : pair q p ∈ P.orderCode)
    (hz : z ∈ t) (fresh : z ∉ a) (win : Window M n t T x z q) :
    ∃ r b, pair r b ∈ X₂ ∧ pair (pair r b) (pair v₀ g) ∈ Y₂ ∧ Uses t j x b := by
  obtain ⟨vm,gs,l⟩ := (D₂).carrier.mp m
  obtain ⟨bp,su⟩ := pair_mem_prod.mp (bounded d vm)
  obtain ⟨hp,hf⟩ := pair_mem_prod.mp bp
  obtain ⟨_,am,_,_,graph⟩ := (first_iff hy).mp hf
  let Z := neighbours C₁ O₁ F₁ t j x v₀ g a
  have nm : Z ∈ M := neighbours_mem W (Q₁).carrier_mem (Q₁).order_mem (D₂).guest ht J₀
    (W.down ht hx) (W.down (Q₁).carrier_mem vm) (short_iff.mp gs).2.1 am
  have sub : Z ⊆ a := fun _ h => (neighbours_iff.mp h).1
  let b := insert z a
  let k := plant z f Z
  obtain ⟨mk,lk⟩ := plant_first W hd dn hi hn d.reg ht hy hf nm sub hz fresh
  let v := pair q (pair b k)
  have rm : v ∈ C₀ := pair_mem_prod.mpr ⟨hq,mk⟩
  have rv : pair v b₀ ∈ O₀ := (together_le W P Q₀ hq mk hp hf).mpr ⟨le,lk⟩
  obtain ⟨rp,rl⟩ := strengthen d (im := J₀) (fun _ => d.ord.1 _ je _) (d.ord.sub je) vm rm rv
  let r := pair v u
  let r' : (Q₁).Conditions := ⟨r,rp⟩
  let v' : (Q₁).Conditions := ⟨v₀,vm⟩
  have down : (Q₁).le r' v' := rl
  obtain ⟨mr,lr⟩ := (D₂).lift_prefix m rp rl
  have letter : image x z ∈ prod t t := pair_mem_prod.mpr ⟨hx,hz⟩
  have wz : pair (image x z) r ∈ U₁ := by
    rw [eq]
    exact rel_pair.mpr ⟨letter,rp,split_iff.mpr ⟨W.down (A₀).carrier_mem rm,
      W.down (short_ground d) su,rel_pair.mpr ⟨letter,rm,split_iff.mpr
        ⟨P.down P.carrier_mem hq,W.down (Q₀).carrier_mem mk,(window_iff W ht hx hz hq).mpr win⟩⟩⟩⟩
  have one := (image_iff W ht hx hz).mpr ⟨win.1,pos_yes (P := Q₁) (p := r') wz⟩
  have new : z ∈ b := mem_insert _ _
  have loop : Hit C₁ O₁ F₁ (pair x x) r :=
    ⟨_,rp,(Q₁).refl r',(guest_bit W ht hx hx rp).mpr (.inl rfl)⟩
  have self : Two M C₁ O₁ F₁ H₁ t r (image x z) (image x z) :=
    (compare_edges W P hn ht hy d je rp hx hx new new (iff_of_true rfl rfl) (.inl loop)
      (iff_of_true (((first_iff hy).mp mk).2.2.2.2.2.1 _ new) loop)).1
  have both (c) (hc : c ∈ letters t) (ec : pair j c ∈ g) :
      Two M C₁ O₁ F₁ H₁ t r (image x z) c ∧
      Two M C₁ O₁ F₁ H₁ t r c (image x z) := by
    rcases shapes.mp hc with ⟨y,hyt,w,hw,rfl⟩|⟨w,hw,rfl⟩
    · have old := cover y (mem_insert_of_mem _ hyt) w hw ec
      have ne : z ≠ w := fun e => fresh (e.symm ▸ old)
      have xy : x ≠ y := by rintro rfl; exact miss ⟨w,hw,ec⟩
      have prev := dec y hyt w hw ec
      have now := decided_mono down prev
      have same : Hit C₁ O₁ F₁ (pair x y) v₀ ↔ Hit C₁ O₁ F₁ (pair x y) r :=
        ⟨hit_mono down,fun h => prev.resolve_right (fun e => e _ rp rl h)⟩
      have sign : pair z w ∈ k ↔ Hit C₁ O₁ F₁ (pair x y) r :=
        (plant_edge graph fresh old).1.trans ((sign_read W ht l hyt hw old ec).trans same)
      exact compare_edges W P hn ht hy d je rp hx hyt new (mem_insert_of_mem _ old)
        (iff_of_false xy ne) now sign
    · have old := cover t (mem_insert _ _) w hw ec
      have ne : z ≠ w := fun e => fresh (e.symm ▸ old)
      exact ⟨(mixed_iff W ht hx hz hw).1.mpr ne,(mixed_iff W ht hx hz hw).2.mpr ne⟩
  have letter' := shapes.mpr (.inl ⟨_,hx,_,hz,rfl⟩)
  obtain ⟨mh,ls⟩ := (D₂).attach hd dn hi d.reg mr letter' ⟨one,self,both⟩
  exact ⟨_,_,mh,(N₂).trans (p := ⟨_,mh⟩) (q := ⟨_,mr⟩) (r := ⟨_,m⟩) ls lr,z,hz,mem_insert _ _⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Successor
end
