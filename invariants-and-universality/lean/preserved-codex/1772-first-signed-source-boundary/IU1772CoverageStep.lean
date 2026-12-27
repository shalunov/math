import IU1772CoverageEdges
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}

/-! With old targets present and the old signs decided, a single
positive preparation event suffices. Strengthening keeps the previous
entry set, and the new edge set is formed in the ground. -/
def ContainsTargets (t j g a : ZFSet.{u}) :=
  ∀ y ∈ insert t t, ∀ w ∈ t, pair j (pair y w) ∈ g → w ∈ a

variable (W : Space M) (P : InternalForcing M) (hn : n ∈ M) (ht : t ∈ M)
    (hy : Pow M (prod t t) Y) (hk : K ∈ M) (hv : V ∈ M)
local notation "Q₀" => firstOrder W hn ht hy
local notation "A₀" => together W P Q₀
local notation "C₀" => InternalForcing.carrier A₀
local notation "O₀" => InternalForcing.orderCode A₀
local notation "F₀" => request M t C₀ K
local notation "H₀" => host M t C₀
local notation "U₀" => lifted W P Q₀ n t V
local notation "s₀" => stageInput W P Q₀ hn ht hk hv

theorem source_step (hd : D ∈ M) (dn : D ∈ n) (hi : i ∈ D) (reg : Regular M n)
    (hx : x ∈ t) (m : pair (pair p (pair a f)) g ∈ (s₀).next.carrier)
    (miss : ¬ Uses t ∅ x g) (cover : ContainsTargets t ∅ g a)
    (dec : Decides C₀ O₀ F₀ t ∅ x (pair p (pair a f)) g)
    (hq : q ∈ P.carrier) (le : pair q p ∈ P.orderCode)
    (hz : z ∈ t) (fresh : z ∉ a) (lt : x ∈ z)
    (hj : j ∈ t) (idx : Index M n t x j) (event : pair (pair j z) q ∈ V) :
    ∃ u b, pair u b ∈ (s₀).next.carrier ∧
      pair (pair u b) (pair (pair p (pair a f)) g) ∈ (s₀).next.orderCode ∧
      pair ∅ (image x z) ∈ b := by
  let d := s₀
  let v := pair p (pair a f)
  obtain ⟨vm,gs,l⟩ := d.carrier.mp m
  obtain ⟨hp,hf⟩ := pair_mem_prod.mp vm
  obtain ⟨_,am,_,_,graph⟩ := (first_iff hy).mp hf
  let N := neighbours C₀ O₀ F₀ t ∅ x v g a
  have nm : N ∈ M := neighbours_mem W (A₀).carrier_mem (A₀).order_mem d.guest ht d.index
    (W.down ht hx) (W.down (A₀).carrier_mem vm) (short_iff.mp gs).2.1 am
  have sub : N ⊆ a := fun _ h => (neighbours_iff.mp h).1
  let b := insert z a
  let k := plant z f N
  obtain ⟨mk,lk⟩ := plant_first W hd dn hi hn reg ht hy hf nm sub hz fresh
  let r := pair q (pair b k)
  have rm : r ∈ C₀ := pair_mem_prod.mpr ⟨hq,mk⟩
  have rv : pair r v ∈ O₀ := (together_le W P Q₀ hq mk hp hf).mpr ⟨le,lk⟩
  let r' : (A₀).Conditions := ⟨r,rm⟩
  let v' : (A₀).Conditions := ⟨v,vm⟩
  have down : (A₀).le r' v' := rv
  obtain ⟨mr,lr⟩ := d.lift_prefix m rm rv
  have wz : pair (image x z) r ∈ U₀ :=
    rel_pair.mpr ⟨pair_mem_prod.mpr ⟨hx,hz⟩,rm,split_iff.mpr
      ⟨P.down P.carrier_mem hq,W.down (Q₀).carrier_mem mk,
        (window_iff W ht hx hz hq).mpr ⟨lt,j,hj,idx,event⟩⟩⟩
  have one : One M C₀ O₀ U₀ t r (image x z) :=
    (image_iff W ht hx hz).mpr ⟨lt,pos_yes (P := A₀) (p := r') wz⟩
  have new : z ∈ b := mem_insert _ _
  have self : Two M C₀ O₀ F₀ H₀ t r (image x z) (image x z) :=
    compare_self W P hn ht hy rm hx new
  have both (c) (hc : c ∈ letters t) (ec : pair ∅ c ∈ g) :
      Two M C₀ O₀ F₀ H₀ t r (image x z) c ∧
      Two M C₀ O₀ F₀ H₀ t r c (image x z) := by
    rcases shapes.mp hc with ⟨y,hyt,w,hw,rfl⟩|⟨w,hw,rfl⟩
    · have old := cover y (mem_insert_of_mem _ hyt) w hw ec
      have ne : z ≠ w := fun eq => fresh (eq.symm ▸ old)
      have xy : x ≠ y := by rintro rfl; exact miss ⟨w,hw,ec⟩
      have prev := dec y hyt w hw ec
      have now := decided_mono down prev
      have same : Hit C₀ O₀ F₀ (pair x y) v ↔ Hit C₀ O₀ F₀ (pair x y) r := by
        refine ⟨hit_mono down,?_⟩
        intro h
        exact prev.resolve_right (fun e => e _ rm rv h)
      have sign : pair z w ∈ k ↔ Hit C₀ O₀ F₀ (pair x y) r :=
        (plant_edge graph fresh old).1.trans ((sign_read W ht l hyt hw old ec).trans same)
      exact compare_both W P hn ht hy rm hx hyt new (mem_insert_of_mem _ old)
        (iff_of_false xy ne) now sign
    · have old := cover t (mem_insert _ _) w hw ec
      have ne : z ≠ w := fun eq => fresh (eq.symm ▸ old)
      exact ⟨(mixed_iff W ht hx hz hw).1.mpr ne,(mixed_iff W ht hx hz hw).2.mpr ne⟩
  have letter := shapes.mpr (.inl ⟨_,hx,_,hz,rfl⟩)
  obtain ⟨mh,ls⟩ := d.attach hd dn hi reg mr letter ⟨one,self,both⟩
  exact ⟨_,_,mh,d.next.trans (p := ⟨_,mh⟩) (q := ⟨_,mr⟩) (r := ⟨_,m⟩) ls lr,mem_insert _ _⟩

end MixedBV.Ground.Relative.Native.Signed
end
