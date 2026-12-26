import WeightSize16410

/-! Internal union and power-set bounds. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {X Y k I r : M.obj}

theorem power_mono (h : M.AtMost X Y) : M.AtMost (M.power X) (M.power Y) := by
  obtain ⟨f,hf,inj⟩ := h
  obtain ⟨R,hR⟩ := M.relate (M.power X) (M.power Y) (M.env f)
    (fun s => ∀ y, M.mem y (s 1) ↔ ∃ x, M.mem x (s 0) ∧ M.atPair (s 2) x y)
    (by sets16410)
  change M.Rel (M.power X) (M.power Y) R (fun a b =>
    ∀ y, M.mem y b ↔ ∃ x, M.mem x a ∧ M.atPair f x y) at hR
  have recover (a b) (ha : M.mem a (M.power X))
      (p : ∀ y, M.mem y b ↔ ∃ x, M.mem x a ∧ M.atPair f x y) (x) :
      M.mem x a ↔ M.mem x X ∧ M.mem (M.app f x) b := by
    constructor
    · intro h
      have hx := (M.laws.power_spec _ _).mp ha x h
      exact ⟨hx,(p _).mpr ⟨x,h,(hf.2 _ hx).2⟩⟩
    · rintro ⟨hx,hy⟩
      obtain ⟨y,h,e⟩ := (p _).mp hy
      exact (inj _ _ (pair_domain hf e).1 hx (map_at hf e)) ▸ h
  apply disjoint_codes hR
  · intro a _
    obtain ⟨b,hb⟩ := M.cut Y (push a (M.env f))
      (fun s => ∃ x, M.mem x (s 1) ∧ M.atPair (s 2) x (s 0)) (by sets16410)
    refine ⟨b,(M.laws.power_spec _ _).mpr (fun _ q => ((hb _).mp q).1),?_⟩
    exact fun y => ⟨fun h => ((hb _).mp h).2,
      fun ⟨x,hx,e⟩ => (hb y).mpr ⟨(pair_domain hf e).2,x,hx,e⟩⟩
  · intro a b y ha hb _ p q
    exact M.laws.ext a b fun x => (recover a y ha p x).trans (recover b y hb q x).symm

theorem cover_bound (hk : M.InfiniteCard k) (hi : M.AtMost I k)
    (cover : ∀ x, M.mem x X → ∃ i, M.mem i I ∧ M.atPair r i x)
    (small : ∀ i, M.mem i I → ∀ B, (∀ x, M.mem x B ↔ M.mem x X ∧ M.atPair r i x) →
      M.AtMost B k) : M.AtMost X k := by
  obtain ⟨C,hC⟩ := M.cartesian X k
  obtain ⟨T,hT⟩ := M.relate I (M.power C) (push X (push r (M.env k)))
    (fun s => ∃ B, (∀ x, M.mem x B ↔ M.mem x (s 2) ∧ M.atPair (s 3) (s 0) x) ∧
      M.Map (s 1) B (s 4) ∧ M.InjOn (s 1) B) (by sets16410)
  change M.Rel I (M.power C) T (fun i f =>
    ∃ B, (∀ x, M.mem x B ↔ M.mem x X ∧ M.atPair r i x) ∧ M.Map f B k ∧ M.InjOn f B) at hT
  obtain ⟨g,hg,p⟩ := select hT fun i hit => by
    obtain ⟨B,hB⟩ := M.cut X (push r (M.env i))
      (fun s => M.atPair (s 1) (s 2) (s 0)) (by sets16410)
    obtain ⟨u,hu,j⟩ := small _ hit B hB
    refine ⟨u,(M.laws.power_spec _ _).mpr ?_,B,hB,hu,j⟩
    intro t ht
    obtain ⟨x,hx,e⟩ := hu.1 _ ht
    exact (hC _).mpr ⟨x,_,((hB _).mp hx).1,(hu.2 _ hx).1,e⟩
  obtain ⟨B,hB⟩ := M.cartesian I k
  obtain ⟨A,hA⟩ := M.cartesian k k
  refine trans ?_ (trans (product_bound hB hA hi (M.refl_bound k)) (square hk hA))
  obtain ⟨R,hR⟩ := M.relate X B (M.env g)
    (fun s => ∃ i u v, s 1 = M.ordered i v ∧ M.atPair (s 2) i u ∧ M.atPair u (s 0) v)
    (by sets16410)
  change M.Rel X B R (fun x y => ∃ i u v, y = M.ordered i v ∧ M.atPair g i u ∧
    M.atPair u x v) at hR
  apply disjoint_codes hR
  · intro x hx
    obtain ⟨i,hit,q⟩ := cover _ hx
    obtain ⟨D,hD,hu,_⟩ := p _ hit
    obtain ⟨hv,v⟩ := hu.2 x ((hD _).mpr ⟨hx,q⟩)
    exact ⟨_,(hB _).mpr ⟨_,_,hit,hv,rfl⟩,_,_,_,rfl,(hg.2 _ hit).2,v⟩
  · rintro x y _ _ _ _ ⟨i,u,v,rfl,a,b⟩ ⟨l,w,z,e,c,d⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    obtain ⟨_,_,h,j⟩ := p i (pair_domain hg a).1
    have e1 := map_at hg a
    have e2 := map_at hg c
    subst u w
    exact j _ _ (pair_domain h b).1 (pair_domain h d).1
      ((map_at h b).trans (map_at h d).symm)

end IU16410.ZFCModel
