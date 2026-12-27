import ClassRosters1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

variable {d e b : M.obj}

/-- Graphs on ordinal labels. Enumeration may repeat, so the product
    table lists every label of the true product. -/
def Tables (G : GroupCode M) (k Q d e b U P R : M.obj) : Prop :=
  (∀ x n, M.atPair U x n ↔ M.mem x k ∧ M.mem n M.omega ∧ M.mem (M.app e x) (M.app b n)) ∧
  (∀ x y z, M.atPair P (M.ordered x y) z ↔ M.mem x k ∧ M.mem y k ∧ M.mem z k ∧
    G.prod (M.app e x) (M.app e y) = M.app e z) ∧
  (∀ x y u, M.atPair R (M.ordered x y) u ↔ M.mem x k ∧ M.mem y k ∧
    M.mem u Q ∧ M.atPair d (M.ordered (M.app e x) (M.app e y)) u)

theorem domain_rel {A B r : M.obj} {L : M.obj → M.obj → Prop}
    (h : M.Rel A B r L) (x y : M.obj) :
    M.atPair r x y ↔ M.mem x A ∧ M.mem y B ∧ L x y := by
  constructor
  · intro p
    obtain ⟨_,_,a,b,e⟩ := h.1 _ p
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    exact ⟨a,b,(h.2 _ _ a b).mp p⟩
  · exact fun ⟨a,b,c⟩ => (h.2 _ _ a b).mpr c

theorem tables {Q : M.obj} (me : M.Map e k G.carrier) (mb : M.Map b M.omega t)
    (d : M.obj) : ∃ U P R, Tables G k Q d e b U P R := by
  obtain ⟨A,a⟩ := M.cartesian k k
  obtain ⟨U,l⟩ := M.relate k M.omega (push e (M.env b))
    (fun v => ∃ x V, M.atPair (v 2) (v 0) x ∧ M.atPair (v 3) (v 1) V ∧ M.mem x V) (by sets16410)
  obtain ⟨P,m⟩ := M.relate A k (push e (M.env G.mul))
    (fun v => ∃ j l x y z, v 0 = M.ordered j l ∧ M.atPair (v 2) j x ∧ M.atPair (v 2) l y ∧
      M.atPair (v 2) (v 1) z ∧ Mult M (v 3) x y z) (by unfold Mult; sets16410)
  obtain ⟨R,r⟩ := M.relate A Q (push e (M.env d))
    (fun v => ∃ j l x y, v 0 = M.ordered j l ∧ M.atPair (v 2) j x ∧ M.atPair (v 2) l y ∧
      Test M (v 3) x y (v 1)) (by unfold Test; sets16410)
  change M.Rel A k P (fun u w => ∃ j l x y z, u = M.ordered j l ∧ M.atPair e j x ∧
    M.atPair e l y ∧ M.atPair e w z ∧ Mult M G.mul x y z) at m
  change M.Rel A Q R (fun u w => ∃ j l x y, u = M.ordered j l ∧ M.atPair e j x ∧
    M.atPair e l y ∧ Test M d x y w) at r
  change M.Rel k M.omega U (fun j n => ∃ x V, M.atPair e j x ∧ M.atPair b n V ∧ M.mem x V) at l
  refine ⟨U,P,R,?_,?_,?_⟩
  · intro x n
    rw [domain_rel l]
    constructor
    · rintro ⟨hx,hn,y,V,xy,nv,yv⟩
      rw [map_at me xy,map_at mb nv]
      exact ⟨hx,hn,yv⟩
    · exact fun ⟨hx,hn,u⟩ => ⟨hx,hn,_,_,(me.2 _ hx).2,(mb.2 _ hn).2,u⟩
  · intro x y z
    rw [domain_rel m]
    constructor
    · rintro ⟨_,hz,_,_,_,_,_,eq,xa,yb,zc,mul⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj eq
      rw [map_at me xa,map_at me yb,map_at me zc]
      exact ⟨(pair_domain me xa).1,(pair_domain me yb).1,hz,
        (mult_iff G (pair_domain me xa).2 (pair_domain me yb).2).mp mul⟩
    · exact fun ⟨hx,hy,hz,eq⟩ => ⟨prod_hit a hx hy,hz,_,_,_,_,_,rfl,
        (me.2 _ hx).2,(me.2 _ hy).2,(me.2 _ hz).2,(mult_iff G (me.2 _ hx).1 (me.2 _ hy).1).mpr eq⟩
  · intro x y u
    rw [domain_rel r]
    constructor
    · rintro ⟨_,hu,_,_,_,_,eq,xa,yb,_,rfl,hit⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj eq
      rw [map_at me xa,map_at me yb]
      exact ⟨(pair_domain me xa).1,(pair_domain me yb).1,hu,hit⟩
    · exact fun ⟨hx,hy,hu,hit⟩ => ⟨prod_hit a hx hy,hu,_,_,_,_,rfl,
        (me.2 _ hx).2,(me.2 _ hy).2,_,rfl,hit⟩

end IU1796.Ground
