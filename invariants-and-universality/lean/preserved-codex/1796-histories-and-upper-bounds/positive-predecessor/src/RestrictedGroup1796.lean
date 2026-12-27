import ProductOperations1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

structure Restricted (k Z : M.obj) : Prop where
  sections : Sections M k Z G.carrier
  neutral : ∀ (H : GroupCode M) d, M.mem (diagram H d) Z → M.app G.id (diagram H d) = H.id
  product : ∀ x y, M.mem x G.carrier → M.mem y G.carrier →
    ∀ (H : GroupCode M) d, M.mem (diagram H d) Z →
      M.app (G.prod x y) (diagram H d) = H.prod (M.app x (diagram H d)) (M.app y (diagram H d))
  inverse : ∀ x, M.mem x G.carrier → ∀ (H : GroupCode M) d, M.mem (diagram H d) Z →
    M.app (G.inverse x) (diagram H d) = H.inverse (M.app x (diagram H d))

variable {Q Z : M.obj}

theorem restricted_group (L : Family M k Q Z) : ∃ R : GroupCode M, Restricted R k Z := by
  obtain ⟨X,s⟩ := sections L
  obtain ⟨e,he,unit⟩ := neutral_section L s
  obtain ⟨P,p⟩ := M.cartesian X X
  obtain ⟨A,a⟩ := M.relate P X (M.env X)
    (fun r => ∃ x y, r 0 = M.ordered x y ∧ SumRows M x y (r 1))
    (by unfold SumRows Plus Components Mult; sets16410)
  change M.Rel P X A (fun z w => ∃ x y, z = M.ordered x y ∧ SumRows M x y w) at a
  obtain ⟨m,mm,mul⟩ := ZFCModel.select a (fun z hz => by
    obtain ⟨x,y,hx,hy,rfl⟩ := (p _).mp hz
    obtain ⟨w,hw,r⟩ := sum_rows L s hx hy
    exact ⟨w,hw,x,y,rfl,r⟩)
  obtain ⟨B,b⟩ := M.relate X X (M.env X)
    (fun r => InvRows M (r 0) (r 1)) (by unfold InvRows Minus Components; sets16410)
  change M.Rel X X B (InvRows M) at b
  obtain ⟨i,mi,inv⟩ := ZFCModel.select b (fun _ hx => inv_rows L s hx)
  have closed {x y} (hx : M.mem x X) (hy : M.mem y X) : M.mem (M.productAt m x y) X :=
    (mm.2 _ (prod_hit p hx hy)).1
  have val {x} (hx : M.mem x X) {H : GroupCode M} {d} (z : M.mem (diagram H d) Z) :=
    ((s _).mp hx).2.1 H d z
  have atMul (x y) (hx : M.mem x X) (hy : M.mem y X)
      (H : GroupCode M) d (z : M.mem (diagram H d) Z) :
      M.app (M.productAt m x y) (diagram H d) = H.prod (M.app x (diagram H d)) (M.app y (diagram H d)) := by
    obtain ⟨_,_,eq,r⟩ := mul _ (prod_hit p hx hy)
    obtain ⟨rfl,rfl⟩ := ordered_inj eq
    exact ((plus_iff H (val hx z) (val hy z)).mp (r _ _ _ _
      (((s _).mp hx).1.2 _ z).2 (((s _).mp hy).1.2 _ z).2
      (((s _).mp (closed hx hy)).1.2 _ z).2)).symm
  have atInv (x) (hx : M.mem x X) (H : GroupCode M) d (z : M.mem (diagram H d) Z) :
      M.app (M.app i x) (diagram H d) = H.inverse (M.app x (diagram H d)) :=
    ((minus_iff H (val hx z)).mp (inv _ hx _ _ _ (((s _).mp hx).1.2 _ z).2
      (((s _).mp (mi.2 _ hx).1).1.2 _ z).2)).symm
  refine ⟨⟨X,m,e,i,he,⟨P,p,mm⟩,mi,?_,?_,?_⟩,s,unit,atMul,atInv⟩
  · intro x y w hx hy hw
    apply section_ext L s (closed (closed hx hy) hw) (closed hx (closed hy hw))
    intro H d z
    rw [atMul _ _ (closed hx hy) hw _ _ z,atMul _ _ hx (closed hy hw) _ _ z,
      atMul _ _ hx hy _ _ z,atMul _ _ hy hw _ _ z]
    exact H.assoc _ _ _ (val hx z) (val hy z) (val hw z)
  · intro x hx
    constructor
    · apply section_ext L s (closed he hx) hx
      intro H d z
      rw [atMul _ _ he hx _ _ z,unit _ _ z]
      exact (H.unit_law _ (val hx z)).1
    · apply section_ext L s (closed hx he) hx
      intro H d z
      rw [atMul _ _ hx he _ _ z,unit _ _ z]
      exact (H.unit_law _ (val hx z)).2
  · intro x hx
    have hi := (mi.2 _ hx).1
    constructor
    · apply section_ext L s (closed hi hx) he
      intro H d z
      rw [atMul _ _ hi hx _ _ z,atInv _ hx _ _ z,unit _ _ z]
      exact (H.inv_law _ (val hx z)).1
    · apply section_ext L s (closed hx hi) he
      intro H d z
      rw [atMul _ _ hx hi _ _ z,atInv _ hx _ _ z,unit _ _ z]
      exact (H.inv_law _ (val hx z)).2

theorem restricted_abelian (L : Family M k Q Z) (R : Restricted G k Z)
    (ab : ∀ (H : GroupCode M) d, M.mem (diagram H d) Z → Abelian H) :
    Abelian G := by
  intro x y hx hy
  apply section_ext L R.sections (product_mem G hx hy) (product_mem G hy hx)
  intro H d z
  rw [R.product _ _ hx hy _ _ z,R.product _ _ hy hx _ _ z]
  exact ab _ _ z _ _ (((R.sections _).mp hx).2.1 H d z) (((R.sections _).mp hy).2.1 H d z)

end IU1796.Ground
