import Core16411

/-! Internal group of all internal K-indexed functions. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace IU16411.Top
open IU16410 ZFCModel
universe u
variable {M : ZFCModel.{u}}

structure Pointwise (H P : GroupCode M) : Prop where
  carrier : ∀ y, M.mem y P.carrier ↔ M.Map y M.K H.carrier
  unit : ∀ i, M.mem i M.K → M.app P.id i = H.id
  mul : ∀ x y, M.mem x P.carrier → M.mem y P.carrier → ∀ i, M.mem i M.K →
    M.app (P.prod x y) i = H.prod (M.app x i) (M.app y i)
  inv : ∀ x, M.mem x P.carrier → ∀ i, M.mem i M.K →
    M.app (P.inverse x) i = H.inverse (M.app x i)

variable {H P : GroupCode M} {x y i : M.obj}
theorem Pointwise.ev (p : Pointwise H P) (hx : M.mem x P.carrier) (hi : M.mem i M.K) :
    M.mem (M.app x i) H.carrier := (((p.carrier _).mp hx).2 _ hi).1

theorem const_map (A : M.obj) {y Y : M.obj} (hy : M.mem y Y) :
    ∃ f, M.Map f A Y ∧ ∀ i, M.mem i A → M.app f i = y := by
  obtain ⟨r,hr⟩ := M.relate A Y (M.env y) (fun s => s 1 = s 2) (by sets16410)
  exact ZFCModel.select hr (fun _ _ => ⟨_,hy,rfl⟩)

def CoProd (M : ZFCModel.{u}) (m x y z : M.obj) := ∀ i a b,
  M.atPair x i a → M.atPair y i b → ∃ c, M.atPair z i c ∧ Mult M m a b c

def CoInv (M : ZFCModel.{u}) (n x y : M.obj) := ∀ i a, M.atPair x i a →
  ∃ b, M.atPair y i b ∧ M.atPair n a b

theorem pointwise (H : GroupCode M) : ∃ P : GroupCode M, Pointwise H P := by
  obtain ⟨X,hX⟩ := M.map_space M.K H.carrier
  obtain ⟨D,hD⟩ := M.cartesian X X
  obtain ⟨e,he,unit⟩ := const_map M.K H.unit_mem
  have heX := (hX _).mpr he
  have ev {x i} (hx : M.mem x X) (hi : M.mem i M.K) := (((hX _).mp hx).2 i hi).1
  obtain ⟨r,hr⟩ := M.relate D X (M.env H.mul)
    (fun s => ∃ x y, s 0 = M.ordered x y ∧ CoProd M (s 2) x y (s 1))
    (by unfold CoProd Mult; sets16410)
  change M.Rel D X r (fun d z => ∃ x y, d = M.ordered x y ∧ CoProd M H.mul x y z) at hr
  have total (d) (hd : M.mem d D) : ∃ z, M.mem z X ∧
      ∃ x y, d = M.ordered x y ∧ CoProd M H.mul x y z := by
    obtain ⟨x,y,hx,hy,rfl⟩ := (hD _).mp hd
    obtain ⟨s,hs⟩ := M.relate M.K H.carrier (push x (push y (M.env H.mul)))
      (fun t => ∃ a b, M.atPair (t 2) (t 0) a ∧ M.atPair (t 3) (t 0) b ∧
        Mult M (t 4) a b (t 1)) (by unfold Mult; sets16410)
    change M.Rel M.K H.carrier s (fun i c => ∃ a b,
      M.atPair x i a ∧ M.atPair y i b ∧ Mult M H.mul a b c) at hs
    obtain ⟨z,hz,k⟩ := ZFCModel.select hs fun i hi => ⟨_,closed H (ev hx hi) (ev hy hi),_,_,
      (((hX _).mp hx).2 i hi).2,(((hX _).mp hy).2 i hi).2,
      (mult H (ev hx hi) (ev hy hi)).mpr rfl⟩
    refine ⟨z,(hX _).mpr hz,x,y,rfl,?_⟩
    intro i a b p q
    have hi := (pair_domain ((hX _).mp hx) p).1
    obtain ⟨a',b',p',q',c⟩ := k i hi
    rw [← map_at ((hX _).mp hx) p',← map_at ((hX _).mp hy) q',
      map_at ((hX _).mp hx) p,map_at ((hX _).mp hy) q] at c
    exact ⟨_,(hz.2 _ hi).2,c⟩
  obtain ⟨m,hm,hmul⟩ := ZFCModel.select hr total
  have mem {x y} (hx : M.mem x X) (hy : M.mem y X) : M.mem (M.productAt m x y) X :=
    (hm.2 _ ((hD _).mpr ⟨x,y,hx,hy,rfl⟩)).1
  have mul (x y) (hx : M.mem x X) (hy : M.mem y X) (i) (hi : M.mem i M.K) :
      M.app (M.productAt m x y) i = H.prod (M.app x i) (M.app y i) := by
    obtain ⟨a,b,h,k⟩ := hmul _ ((hD _).mpr ⟨x,y,hx,hy,rfl⟩)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) h
    obtain ⟨c,hc,v⟩ := k _ _ _ (((hX _).mp hx).2 _ hi).2 (((hX _).mp hy).2 _ hi).2
    exact (map_at ((hX _).mp (mem hx hy)) hc).trans ((mult H (ev hx hi) (ev hy hi)).mp v)
  obtain ⟨s,hs⟩ := M.relate X X (M.env H.inv) (fun t => CoInv M (t 2) (t 0) (t 1))
    (by unfold CoInv; sets16410)
  change M.Rel X X s (CoInv M H.inv) at hs
  have it (x) (hx : M.mem x X) : ∃ y, M.mem y X ∧ CoInv M H.inv x y := by
    obtain ⟨r',h'⟩ := M.relate M.K H.carrier (push x (M.env H.inv))
      (fun t => ∃ a, M.atPair (t 2) (t 0) a ∧ M.atPair (t 3) a (t 1)) (by sets16410)
    change M.Rel M.K H.carrier r' (fun i b => ∃ a, M.atPair x i a ∧ M.atPair H.inv a b) at h'
    obtain ⟨y,hy,k⟩ := ZFCModel.select h' (fun i hi => ⟨_,(H.unary.2 _ (ev hx hi)).1,
      _,(((hX _).mp hx).2 _ hi).2,(H.unary.2 _ (ev hx hi)).2⟩)
    refine ⟨y,(hX _).mpr hy,?_⟩
    intro i a p
    have hi := (pair_domain ((hX _).mp hx) p).1
    obtain ⟨b,q,w⟩ := k i hi
    rw [← map_at ((hX _).mp hx) q, map_at ((hX _).mp hx) p] at w
    exact ⟨_,(hy.2 _ hi).2,w⟩
  obtain ⟨n,hn,k⟩ := ZFCModel.select hs it
  have inv (x) (hx : M.mem x X) (i) (hi : M.mem i M.K) :
      M.app (M.app n x) i = H.inverse (M.app x i) := by
    obtain ⟨b,hb,p⟩ := k x hx _ _ (((hX _).mp hx).2 i hi).2
    exact (map_at ((hX _).mp (hn.2 _ hx).1) hb).trans (map_at H.unary p).symm
  have ext {x y} (hx : M.mem x X) (hy : M.mem y X) := IU16411.ext ((hX _).mp hx) ((hX _).mp hy)
  refine ⟨⟨X,m,e,n,heX,⟨D,hD,hm⟩,hn,?_,?_,?_⟩,hX,unit,mul,inv⟩
  · intro x y z hx hy hz
    apply ext (mem (mem hx hy) hz) (mem hx (mem hy hz))
    intro i hi
    rw [mul _ _ (mem hx hy) hz i hi,mul _ _ hx (mem hy hz) i hi,
      mul x y hx hy i hi,mul y z hy hz i hi]
    exact H.assoc _ _ _ (ev hx hi) (ev hy hi) (ev hz hi)
  · intro x hx
    constructor
    · apply ext (mem heX hx) hx
      intro i hi
      rw [mul _ _ heX hx i hi,unit _ hi]
      exact (H.unit_law _ (ev hx hi)).1
    · apply ext (mem hx heX) hx
      intro i hi
      rw [mul _ _ hx heX i hi,unit _ hi]
      exact (H.unit_law _ (ev hx hi)).2
  · intro x hx
    have u := (hn.2 x hx).1
    constructor
    · apply ext (mem u hx) heX
      intro i hi
      rw [mul _ _ u hx i hi,unit _ hi,inv x hx i hi]
      exact (H.inv_law _ (ev hx hi)).1
    · apply ext (mem hx u) heX
      intro i hi
      rw [mul _ _ hx u i hi,unit _ hi,inv x hx i hi]
      exact (H.inv_law _ (ev hx hi)).2

end IU16411.Top
