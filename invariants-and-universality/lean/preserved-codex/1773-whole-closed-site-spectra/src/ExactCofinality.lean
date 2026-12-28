import ExactListing

/-! Countability in M is measured with graphs in M. The only ambient
comparison used below is the public upper bound from an actual coded graph. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
universe u
namespace ClosedSites.Shared
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Model
open scoped Classical
variable {M D L V S T E J a b i j k r x y z f g X Y : ZFSet.{u}} {δ : Ordinal.{u}}
open MixedBV.Ground.Relative.Native MixedBV.Ground.Relative.Native.Signed
open MixedBV.Ground.Relative.Native.Signed.Fusion
open Ordinal Order
local notation "Ω" => ord ω
variable {α β : Ordinal.{u}} {C : Set (Set.Iic δ)}


theorem ordinal_code (α : Ordinal.{u}) : OrdinalSet (ord α) := by
  have tr (β : Ordinal.{u}) : ∀ x ∈ ord β, ∀ y ∈ x, y ∈ ord β := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := element hx
    obtain ⟨b,hb,rfl⟩ := element hy
    exact order_code.mpr (hb.trans ha)
  refine ⟨tr α,?_,?_⟩
  · intro x hx
    obtain ⟨a,_,rfl⟩ := element hx
    exact tr a
  · intro x hx y hy
    obtain ⟨a,_,rfl⟩ := element hx
    obtain ⟨b,_,rfl⟩ := element hy
    exact (lt_trichotomy a b).imp order_code.mpr
      (Or.imp (congrArg ord) order_code.mpr)

theorem code_mem (W : Space M) (hd : ord δ ∈ M) (h : α ≤ δ) : ord α ∈ M := by
  rcases h.eq_or_lt with rfl|k
  · exact hd
  · exact W.down hd (order_code.mpr k)

theorem natural (x : ZFSet.{u}) : x ∈ Ω ↔ ∃ n : ℕ, x = ord n := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := element h
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp ha
    exact ⟨n,rfl⟩
  · rintro ⟨n,rfl⟩
    exact order_code.mpr (natCast_lt_omega0 n)

theorem nat_in (n : ℕ) : ord (n : Ordinal.{u}) ∈ Ω :=
  order_code.mpr (natCast_lt_omega0 n)

theorem finite_bound (o : OrdinalSet L) (limit : Limit L)
    (k : ℕ) (F : ZFSet.{u}) (graph : IsFunc (ord (k : Ordinal.{u})) L F) :
    ∃ y ∈ L, ∀ j ∈ ord (k : Ordinal.{u}), ∀ x, pair j x ∈ F → x ∈ y := by
  have bound (n : ℕ) (le : n ≤ k) :
      ∃ y ∈ L, ∀ j ∈ ord (n : Ordinal.{u}), ∀ x, pair j x ∈ F → x ∈ y := by
    induction n with
    | zero =>
      obtain ⟨y,hy,_⟩ := limit.1
      refine ⟨y,hy,fun _ h => ?_⟩
      obtain ⟨a,ha,_⟩ := element h
      simp at ha
    | succ n ih =>
      obtain ⟨z,hz,old⟩ := ih (Nat.le_of_succ_le le)
      have nk : (n : Ordinal.{u}) < k := by exact_mod_cast (show n < k from le)
      obtain ⟨w,edge,e⟩ := graph.2 _ (order_code.mpr nk)
      have hw := (pair_mem_prod.mp (graph.1 edge)).2
      have high : ∃ y ∈ L, z ∈ y ∧ w ∈ y := by
        rcases o.2.2 z hz w hw with lt|eq|gt
        · obtain ⟨y,hy,q⟩ := limit.2 w hw
          exact ⟨y,hy,o.2.1 _ hy _ q _ lt,q⟩
        · obtain ⟨y,hy,q⟩ := limit.2 w hw
          exact ⟨y,hy,eq.symm ▸ q,q⟩
        · obtain ⟨y,hy,q⟩ := limit.2 z hz
          exact ⟨y,hy,q,o.2.1 _ hy _ q _ gt⟩
      obtain ⟨y,hy,zy,wy⟩ := high
      refine ⟨y,hy,?_⟩
      intro j hj x jx
      obtain ⟨a,ha,rfl⟩ := element hj
      rw [Nat.cast_succ] at ha
      have ha : a ≤ (n : Ordinal.{u}) := lt_succ_iff.mp ha
      rcases ha.eq_or_lt with rfl|lt
      · exact (e _ jx).symm ▸ wy
      · exact o.2.1 _ hy _ zy _ (old _ (order_code.mpr lt) _ jx)
  exact bound k le_rfl

theorem width (hyp : Hyp M (ord δ) L) (s : Scale M (ord δ) L V) :
    (ω : Ordinal.{u}) ≤ δ := by
  by_contra! lt
  obtain ⟨k,rfl⟩ := Ordinal.lt_omega0.mp lt
  obtain ⟨F,_,funF,hit⟩ := hyp.cf.2.1
  obtain ⟨t,ht⟩ := index_nonempty hyp s
  obtain ⟨r,tr,_⟩ := s.1.1.2 _ ht
  have lim : Limit L := ⟨⟨r,(pair_mem_prod.mp (s.1.1.1 tr)).2,rfl⟩,fun y hy => by
    obtain ⟨z,hz,yz,_⟩ := s.1.unbounded y hy
    exact ⟨z,hz,yz⟩⟩
  obtain ⟨y,hy,h⟩ := finite_bound hyp.singular.1.1.1 lim k F funF
  obtain ⟨i,hi,x,_,ix,e⟩ := hit y hy
  exact e.elim (fun eq => mem_irrefl _ (eq ▸ h i hi _ ix)) (mem_asymm (h i hi _ ix))

theorem countable_limit (W : Space M) (hw : Ω ∈ M) (m : ord α ∈ M) (h : Cof M (ord α) Ω) :
    IsSuccLimit α ∧ α.cof = Cardinal.aleph0 := by
  obtain ⟨F,_,cof⟩ := h.2.1
  obtain ⟨z,hz,_⟩ := cof.1.2 _ (nat_in 0)
  obtain ⟨a,ha,_⟩ := element (pair_mem_prod.mp (cof.1.1 hz)).2
  have lim : IsSuccLimit α := by
    apply Reaches.limit (T := Set.Iio α)
    refine reaches_iff.mpr ⟨bot_le.trans_lt ha,?_⟩
    intro b hb
    by_contra! no
    let O := ord (1 : Ordinal.{u})
    have one : O ∈ Ω := order_code.mpr Ordinal.one_lt_omega0
    let g := prod O ({ord b} : ZFSet.{u})
    have bm : ord b ∈ M := W.down m (order_code.mpr hb)
    apply h.2.2 _ one
    refine ⟨g,W.prod (W.down hw one) (singleton_mem W bm),⟨?_,?_⟩,?_⟩
    · intro p hp
      obtain ⟨i,hi,y,hy,rfl⟩ := mem_prod.mp hp
      obtain rfl := ZFSet.mem_singleton.mp hy
      exact pair_mem_prod.mpr ⟨hi,order_code.mpr hb⟩
    · intro i hi
      exact ⟨_,pair_mem_prod.mpr ⟨hi,ZFSet.mem_singleton.mpr rfl⟩,
        fun _ k => ZFSet.mem_singleton.mp (pair_mem_prod.mp k).2⟩
    · intro y hy
      obtain ⟨t,ht,rfl⟩ := element hy
      have zo : ord 0 ∈ O := order_code.mpr zero_lt_one
      refine ⟨_,zo,_,order_code.mpr hb,pair_mem_prod.mpr ⟨zo,ZFSet.mem_singleton.mpr rfl⟩,?_⟩
      rcases lt_trichotomy t b with lt|rfl|gt
      · exact .inr (order_code.mpr lt)
      · exact .inl rfl
      · exact (ht.not_ge (no t ht gt)).elim
  have upper : α.cof ≤ Cardinal.aleph0 := by
    apply cof_bound (F := F)
    rwa [Cardinal.ord_aleph0]
  exact ⟨lim,le_antisymm upper (Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr lim))⟩

def GroundClosed (M : ZFSet.{u}) (C : Set (Set.Iic δ)) : Prop :=
  closedSet C ∈ M ∧ IsClosed C ∧
    ∀ p : Tip C, Cof M (ord p.val.val) Ω

theorem admissible (W : Space M) (hw : Ω ∈ M) (h : GroundClosed M C) :
    Admissible C := ⟨h.2.1,fun i hi iso => (countable_limit W hw (W.down h.1 ((set_decode C i).mpr hi)) (h.2.2 ⟨i,hi,iso⟩)).2⟩

end ClosedSites.Shared
end
