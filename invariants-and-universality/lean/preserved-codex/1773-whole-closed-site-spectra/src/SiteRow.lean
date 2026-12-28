import SiteGround

/-! Internal supremum of the actual scale. The entries are read from
the model's graph V. Their sizes need not be ambient cardinals. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1600000
noncomputable section
universe u
namespace ClosedSites.Model
open ZFSet Set Order IUActualGroundForcing MixedBV.Ground
open scoped Classical
variable {δ : Ordinal.{u}}
open MixedBV.Ground.Relative
variable {M N D L V S T E J r s : ZFSet.{u}}


structure Row (N : ZFSet.{u}) (δ : Ordinal.{u}) (L V : ZFSet.{u}) : Prop where
  space : Space N
  domain : ord δ ∈ N
  target : L ∈ N
  ordinal : OrdinalSet L
  graph : V ∈ N
  scale : Scale N (ord δ) L V

/-- The union of precisely the entries before the given ordinal. -/
def initialUnion (L V : ZFSet.{u}) (a : Ordinal.{u}) :=
  ZFSet.sep (fun y => ∃ j ∈ ord a, ∃ r ∈ L, pair j r ∈ V ∧ y ∈ r) L

theorem restrict_graph (U : Space N) {X Y F : ZFSet.{u}}
    (hF : F ∈ N) (f : IsFunc X Y F) (hr : r ∈ N) (hs : s ∈ N)
    (sub : r ⊆ X) (into : ∀ x ∈ r, ∀ y, pair x y ∈ F → y ∈ s) :
    ∃ K ∈ N, IsFunc r s K ∧ ∀ x ∈ r, ∀ y, pair x y ∈ K ↔ pair x y ∈ F := by
  have par : Params N (fun _ => F) := fun _ => hF
  obtain ⟨K,hK,e⟩ := select U (U.prod hr hs) par (Test.mem input (parameter par 0))
  have eq (x) (hx : x ∈ r) (y) : pair x y ∈ K ↔ pair x y ∈ F := by
    rw [e]
    exact ⟨fun h => h.2,fun h => ⟨pair_mem_prod.mpr ⟨hx,into x hx y h⟩,h⟩⟩
  refine ⟨K,hK,⟨fun z hz => ((e z).mp hz).1,?_⟩,eq⟩
  intro x hx
  obtain ⟨y,hy,uniq⟩ := f.2 x (sub hx)
  exact ⟨y,(eq x hx y).mpr hy,fun z hz => uniq z ((eq x hx z).mp hz)⟩

theorem initial_segment (U : Space N) {x y : ZFSet.{u}} (hx : x ∈ N)
    (hy : y ∈ N) (sub : x ⊆ y) (ho : OrdinalSet x)
    (cof : ∀ t ∈ x, ∃ u ∈ x, t ∈ u ∧ Initial N u) : Initial N x := by
  refine ⟨ho,?_⟩
  rintro t ht ⟨F,hF,f⟩
  obtain ⟨u,hu,tu,k⟩ := cof t ht
  obtain ⟨K,hK,w,eq⟩ := restrict_graph U hF f.1 (U.down hy (sub hu)) (U.down hx ht)
    (fun z hz => ho.1 u hu z hz) (fun _ _ _ h => (pair_mem_prod.mp (f.1.1 h)).2)
  apply k.2 _ tu
  refine ⟨K,hK,w,?_⟩
  intro a b c ac bc
  exact f.2 _ _ _ ((eq a (pair_mem_prod.mp (w.1 ac)).1 c).mp ac)
    ((eq b (pair_mem_prod.mp (w.1 bc)).1 c).mp bc)

namespace Row
variable (H : Row N δ L V) {a : Ordinal.{u}} {j k : δ.ToType}

def value (j : δ.ToType) : ZFSet.{u} :=
  (H.scale.1.1.2 _ (listed δ j)).choose

theorem edge (j : δ.ToType) : pair (ord (position j)) (H.value j) ∈ V :=
  (H.scale.1.1.2 _ (listed δ j)).choose_spec.1

theorem inside (j : δ.ToType) : H.value j ∈ L :=
  (pair_mem_prod.mp (H.scale.1.1.1 (H.edge j))).2

theorem identify {z : ZFSet.{u}} (h : pair (ord (position j)) z ∈ V) : z = H.value j :=
  (H.scale.1.1.2 _ (listed δ j)).unique h (H.edge j)

theorem regular (j : δ.ToType) : ord δ ∈ H.value j ∧ Regular N (H.value j) :=
  H.scale.1.2.1 _ (listed δ j) _ (H.inside j) (H.edge j)

theorem up (lt : position j < position k) : H.value j ∈ H.value k := by
  obtain ⟨s,hs,_,_,next,_⟩ := (H.scale.2 _ (listed δ k) _ (H.inside k) (H.edge k)).1
    _ (order_code.mpr lt) _ (H.inside j) (H.edge j)
  exact (H.ordinal.sub (H.inside k)).1 s hs _ next.1

theorem up_iff : H.value j ∈ H.value k ↔ position j < position k := by
  refine ⟨fun h => ?_,H.up⟩
  rcases lt_trichotomy (position j) (position k) with hlt|e|hgt
  · exact hlt
  · obtain rfl := position_mono.injective e
    exact (mem_irrefl _ h).elim
  · exact (mem_asymm h (H.up hgt)).elim

include H

theorem cut_iff (ha : a ≤ δ) (x : ZFSet.{u}) :
    x ∈ initialUnion L V a ↔ ∃ j : δ.ToType, position j < a ∧ x ∈ H.value j := by
  rw [initialUnion,ZFSet.mem_sep]
  constructor
  · rintro ⟨_,i,hi,t,_,e,h⟩
    obtain ⟨b,hb,rfl⟩ := element hi
    obtain ⟨j,rfl⟩ := coordinate (hb.trans_le ha)
    exact ⟨j,hb,H.identify e ▸ h⟩
  · rintro ⟨j,hj,h⟩
    exact ⟨H.ordinal.1 _ (H.inside j) x h,_,order_code.mpr hj,_,H.inside j,H.edge j,h⟩

theorem last : initialUnion L V δ = L := by
  ext x
  constructor
  · exact fun h => (ZFSet.mem_sep.mp h).1
  · intro hx
    obtain ⟨i,hi,t,ht,e,h⟩ := H.scale.1.2.2 _ hx
    exact ZFSet.mem_sep.mpr ⟨hx,i,hi,t,ht,e,h⟩

theorem cut_mem (ha : a ≤ δ) : initialUnion L V a ∈ N := by
  have hi : ord a ∈ N := by
    rcases ha.eq_or_lt with e|lt
    · exact e ▸ H.domain
    · exact H.space.down H.domain (order_code.mpr lt)
  have p := (two hi H.target).cons H.graph
  obtain ⟨X,hx,eq⟩ := select H.space H.target p (Test.someIn H.space (parameter p 1)
    (Test.someIn H.space (parameter p 2).up
      ((Test.edge H.space Slot.new.up Slot.new (parameter p 0).up.up).and
        (Test.mem input.up.up Slot.new))))
  have e : initialUnion L V a = X := ZFSet.ext fun x =>
    ZFSet.mem_sep.trans (eq x).symm
  exact e.symm ▸ hx

theorem cut_ordinal (ha : a ≤ δ) : OrdinalSet (initialUnion L V a) := by
  have sub : initialUnion L V a ⊆ L := fun _ h => (ZFSet.mem_sep.mp h).1
  refine ⟨?_,fun x hx => H.ordinal.2.1 _ (sub hx),
    fun x hx y hy => H.ordinal.2.2 _ (sub hx) _ (sub hy)⟩
  intro x hx y hy
  obtain ⟨j,hj,hx'⟩ := (H.cut_iff ha x).mp hx
  exact (H.cut_iff ha y).mpr ⟨j,hj,(H.ordinal.sub (H.inside j)).1 _ hx' _ hy⟩

theorem site_below (ha : a ≤ δ) (lim : IsSuccLimit a) (e : position j < a) :
    H.value j ∈ initialUnion L V a := by
  obtain ⟨k,hk⟩ := coordinate ((lim.succ_lt e).trans_le ha)
  exact (H.cut_iff ha _).mpr ⟨k,hk.trans_lt (lim.succ_lt e),
    H.up ((lt_succ _).trans_eq hk.symm)⟩

theorem cut_initial (ha : a ≤ δ) (lim : IsSuccLimit a) :
    Initial N (initialUnion L V a) := by
  apply initial_segment H.space (H.cut_mem ha) H.target
    (fun _ h => (ZFSet.mem_sep.mp h).1) (H.cut_ordinal ha)
  intro t ht
  obtain ⟨j,hj,k⟩ := (H.cut_iff ha t).mp ht
  exact ⟨_,H.site_below ha lim hj,k,(H.regular j).2.1⟩

theorem cut_singular (ha : a ≤ δ) (lim : IsSuccLimit a) :
    Singular N (initialUnion L V a) ∧
    ∃ d ∈ initialUnion L V a, Cof N (initialUnion L V a) d ∧ (d = ord a ∨ d ∈ ord a) := by
  let R := initialUnion L V a
  obtain ⟨j,je⟩ := coordinate (lim.pos.trans_le ha)
  have jr := H.site_below ha lim (je.trans_lt lim.pos)
  have ho : OrdinalSet R := H.cut_ordinal ha
  have dr : ord δ ∈ R := ho.1 _ jr _ (H.regular j).1
  have ar : ord a ∈ R := by
    rcases ha.eq_or_lt with e|l
    · exact e ▸ dr
    · exact ho.1 _ dr _ (order_code.mpr l)
  have sub : ord a ⊆ ord δ := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := element hx
    exact order_code.mpr (ht.trans_le ha)
  have xr : ∀ x ∈ ord a, ∀ y, pair x y ∈ V → y ∈ R := by
    intro x hx y eq
    obtain ⟨t,ht,rfl⟩ := element hx
    obtain ⟨k,rfl⟩ := coordinate (ht.trans_le ha)
    rw [H.identify eq]
    exact H.site_below ha lim ht
  obtain ⟨K,hK,func,eq⟩ := restrict_graph H.space H.graph H.scale.1.1
    (H.space.down (H.cut_mem ha) ar) (H.cut_mem ha) sub xr
  have k : Cofinal (ord a) R K := by
    refine ⟨func,?_⟩
    intro y hy
    obtain ⟨l,hl,hyl⟩ := (H.cut_iff ha y).mp hy
    exact ⟨_,order_code.mpr hl,_,H.site_below ha lim hl,
      (eq _ (order_code.mpr hl) _).mpr (H.edge l),Or.inr hyl⟩
  have inf : Relative.Infinite N R := by
    refine ⟨H.cut_initial ha lim,?_⟩
    intro hf
    obtain ⟨t,_,step⟩ := hf.2.1 ⟨_,ar,rfl⟩
    obtain ⟨l,hl,tl⟩ := (H.cut_iff ha t).mp step.1
    rcases step.2.2 _ (H.site_below ha lim hl) with k'|e
    · exact mem_asymm tl k'
    · exact mem_irrefl _ (e ▸ tl)
  obtain ⟨d,⟨hd,hit,least⟩,_⟩ := ho.least
    (d := fun d => ∃ F ∈ N, Cofinal d R F) ⟨_,ar,K,hK,k⟩
  have cf : Cof N R d := ⟨ho.sub hd,hit,least⟩
  refine ⟨⟨inf,d,hd,cf⟩,d,hd,cf,?_⟩
  rcases ho.2.2 _ hd _ ar with lt|e|gt
  · exact Or.inr lt
  · exact Or.inl e
  · exact (least _ gt ⟨K,hK,k⟩).elim

end Row
end ClosedSites.Model
end
