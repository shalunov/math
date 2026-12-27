import ProductSections1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

variable {Q Z X : M.obj}

def Plus (M : ZFCModel.{0}) (z x y w : M.obj) :=
  ∃ A m e i d, Components M z A m e i d ∧ Mult M m x y w

def Minus (M : ZFCModel.{0}) (z x w : M.obj) :=
  ∃ A m e i d, Components M z A m e i d ∧ M.atPair i x w

theorem plus_iff {d x y w : M.obj} (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
    Plus M (diagram G d) x y w ↔ G.prod x y = w := by
  constructor
  · rintro ⟨_,_,_,_,_,c,h⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := tuple_inj (components_iff.mp c)
    exact (mult_iff G hx hy).mp h
  · exact fun h => ⟨G.carrier,G.mul,G.id,G.inv,d,components_iff.mpr rfl,(mult_iff G hx hy).mpr h⟩

theorem minus_iff {d x w : M.obj} (hx : M.mem x G.carrier) :
    Minus M (diagram G d) x w ↔ G.inverse x = w := by
  constructor
  · rintro ⟨_,_,_,_,_,c,h⟩
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := tuple_inj (components_iff.mp c)
    exact map_at G.unary h
  · rintro rfl
    exact ⟨G.carrier,G.mul,G.id,G.inv,d,components_iff.mpr rfl,(G.unary.2 _ hx).2⟩

def SumRows (M : ZFCModel.{0}) (x y w : M.obj) :=
  ∀ z a b c, M.atPair x z a → M.atPair y z b → M.atPair w z c → Plus M z a b c

def InvRows (M : ZFCModel.{0}) (x w : M.obj) :=
  ∀ z a c, M.atPair x z a → M.atPair w z c → Minus M z a c

theorem sum_rows (L : Family M k Q Z) (s : Sections M k Z X)
    {x y : M.obj} (hx : M.mem x X) (hy : M.mem y X) :
    ∃ w, M.mem w X ∧ SumRows M x y w := by
  obtain ⟨mx,ex,A,fa,ax⟩ := (s _).mp hx
  obtain ⟨my,ey,B,fb,by'⟩ := (s _).mp hy
  obtain ⟨r,c⟩ := M.relate Z k (push x (M.env y))
    (fun v => ∀ a b, M.atPair (v 2) (v 0) a → M.atPair (v 3) (v 0) b →
      Plus M (v 0) a b (v 1)) (by unfold Plus Components Mult; sets16410)
  change M.Rel Z k r (fun z w => ∀ a b, M.atPair x z a → M.atPair y z b → Plus M z a b w) at c
  obtain ⟨w,m,h⟩ := choose_rows L c (fun H d _ hz _ => by
    refine ⟨_,product_mem H (ex _ _ hz) (ey _ _ hz),fun a b u v => ?_⟩
    rw [← map_at mx u,← map_at my v]
    exact (plus_iff H (ex _ _ hz) (ey _ _ hz)).mpr rfl)
  have atZ (H : GroupCode M) d (hz : M.mem (diagram H d) Z) :
      M.app w (diagram H d) = H.prod (M.app x (diagram H d)) (M.app y (diagram H d)) :=
    ((plus_iff H (ex _ _ hz) (ey _ _ hz)).mp
      (h _ hz _ _ (mx.2 _ hz).2 (my.2 _ hz).2)).symm
  refine ⟨w,(s w).mpr ⟨m,?_,_,finite_union fa fb,?_⟩,?_⟩
  · intro H d hz
    rw [atZ _ _ hz]
    exact product_mem H (ex _ _ hz) (ey _ _ hz)
  · intro H d hz no
    have na := fun ha => no ((M.laws.union_spec _ _).mpr ⟨A,(M.laws.pair_spec _ _ _).mpr (.inl rfl),ha⟩)
    have nb := fun hb => no ((M.laws.union_spec _ _).mpr ⟨B,(M.laws.pair_spec _ _ _).mpr (.inr rfl),hb⟩)
    rw [atZ _ _ hz,ax _ _ hz na,by' _ _ hz nb]
    exact (H.unit_law _ H.unit_mem).1
  · intro z a b u e f p
    rw [← map_at m p]
    exact h _ (pair_domain m p).1 _ _ e f

theorem inv_rows (L : Family M k Q Z) (s : Sections M k Z X)
    {x : M.obj} (hx : M.mem x X) : ∃ w, M.mem w X ∧ InvRows M x w := by
  obtain ⟨mx,ex,A,fa,ax⟩ := (s _).mp hx
  obtain ⟨r,c⟩ := M.relate Z k (M.env x)
    (fun v => ∀ a, M.atPair (v 2) (v 0) a → Minus M (v 0) a (v 1))
    (by unfold Minus Components; sets16410)
  change M.Rel Z k r (fun z w => ∀ a, M.atPair x z a → Minus M z a w) at c
  obtain ⟨w,m,h⟩ := choose_rows L c (fun H d _ hz _ => by
    refine ⟨_,inverse_mem H (ex _ _ hz),fun a u => ?_⟩
    rw [← map_at mx u]
    exact (minus_iff H (ex _ _ hz)).mpr rfl)
  have atZ (H : GroupCode M) d (hz : M.mem (diagram H d) Z) :
      M.app w (diagram H d) = H.inverse (M.app x (diagram H d)) :=
    ((minus_iff H (ex _ _ hz)).mp (h _ hz _ (mx.2 _ hz).2)).symm
  refine ⟨w,(s w).mpr ⟨m,?_,A,fa,?_⟩,?_⟩
  · intro H d hz
    rw [atZ _ _ hz]
    exact inverse_mem H (ex _ _ hz)
  · intro H d hz no
    rw [atZ _ _ hz,ax _ _ hz no,inverse_identity H]
  · intro z a u e p
    rw [← map_at m p]
    exact h _ (pair_domain m p).1 _ e

end IU1796.Ground
