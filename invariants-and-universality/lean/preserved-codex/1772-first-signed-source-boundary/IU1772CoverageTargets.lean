import IU1772CoverageSupports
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

/-! Arbitrary legal supports can have all their targets put on
the first graph at once. New vertices only need their loops. -/
theorem grow_all (W : Space M) (hn : n ∈ M) (reg : Regular M n) (ht : t ∈ M)
    (hy : Pow M (prod t t) Y) (hj : j ∈ M)
    (sg : g ∈ support M n t j) (legal : Legal C O M U F H t j p g)
    (ha : pair a f ∈ first M n t Y) :
    ∃ b k, pair b k ∈ first M n t Y ∧ Induced b k a f ∧ ContainsTargets t j g b := by
  obtain ⟨sub,am,sm,fm,sq,loops,sym⟩ := (first_iff hy).mp ha
  obtain ⟨tm,st⟩ := targets_small W hn ht hj sg legal
  let b := a ∪ targets t j g
  let d := pairSep (fun x y => x = y) b b
  have bm : b ∈ M := W.union am tm
  have dm : d ∈ M := relation W bm bm (two ht ht) _ (Test.eq Slot.new.up Slot.new)
  have ab : a ⊆ b := fun _ e => mem_union.mpr (.inl e)
  have bt : b ⊆ t := fun _ e => (mem_union.mp e).elim (fun m => sub m) (fun m => (targets_iff.mp m).1)
  refine ⟨b,f ∪ d,(first_iff hy).mpr ⟨bt,bm,small_union W hn reg am tm sm st,W.union fm dm,
    ?_,fun x hx => mem_union.mpr (.inr (rel_pair.mpr ⟨hx,hx,rfl⟩)),?_⟩,⟨ab,?_⟩,
    fun y hy' z hz k => mem_union.mpr (.inr (targets_iff.mpr ⟨hz,y,hy',k⟩))⟩
  · intro x hx
    rcases mem_union.mp hx with l|l
    · obtain ⟨y,hy',z,hz,rfl⟩ := mem_prod.mp (sq l)
      exact pair_mem_prod.mpr ⟨ab hy',ab hz⟩
    exact rel_sub l
  · intro x _ y _ e
    rcases mem_union.mp e with old|new
    · obtain ⟨hx,hy'⟩ := pair_mem_prod.mp (sq old)
      exact mem_union.mpr (.inl (sym _ hx _ hy' old))
    have eq : x = y := (rel_pair.mp new).2.2
    rw [eq] at new ⊢
    exact mem_union.mpr (.inr new)
  · intro x hx y _
    refine ⟨fun e => (mem_union.mp e).elim id ?_,fun l => mem_union.mpr (.inl l)⟩
    intro l
    have eq : x = y := (rel_pair.mp l).2.2
    rw [← eq]
    exact loops _ hx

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

theorem settle_decided (reg : Regular M n) (sg : g ∈ support M n t ∅)
    (v : (A₀).Conditions) (legal : Legal C₀ O₀ M U F₀ H t ∅ v.val g)
    (dec : Decides C₀ O₀ F₀ t ∅ x v.val g) :
    ∃ u : (A₀).Conditions, (A₀).le u v ∧ Settled M C₀ O₀ F₀ t ∅ x g u.val := by
  obtain ⟨p,hp,a,f,ha,ev⟩ := decompose W P hn ht hy v.property
  obtain ⟨b,k,hb,ind,cover⟩ := grow_all W hn reg ht hy (empty_mem W ht) sg legal ha
  obtain ⟨_,am,_,fm,_⟩ := (first_iff hy).mp ha
  obtain ⟨_,bm,_,km,_⟩ := (first_iff hy).mp hb
  have cp : pair p (pair b k) ∈ C₀ := pair_mem_prod.mpr ⟨hp,hb⟩
  have le : pair (pair b k) (pair a f) ∈ (Q₀).orderCode :=
    rel_pair.mpr ⟨hb,ha,(cmp_iff bm km am fm).mpr ind⟩
  let u : (A₀).Conditions := ⟨_,cp⟩
  have lower : (A₀).le u v := by
    unfold InternalForcing.le
    rw [ev]
    exact (together_le W P Q₀ hp hb hp ha).mpr ⟨P.refl ⟨p,hp⟩,le⟩
  exact ⟨u,lower,(settled_iff W P hn ht hy cp).mpr
    ⟨cover,fun y h w hw e => decided_mono lower (dec y h w hw e)⟩⟩

end MixedBV.Ground.Relative.Native.Signed
end
