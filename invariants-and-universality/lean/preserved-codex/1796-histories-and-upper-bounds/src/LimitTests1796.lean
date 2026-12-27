import PowerAlgebra1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G : GroupCode M) {t d W U A x y l : M.obj}

structure PreGauge (d : M.obj) : Prop where
  upper : ∀ x y, M.mem x G.carrier → M.mem y G.carrier →
    ∀ q r : Radius M, q.le r → q.small d x y → r.small d x y
  diag : ∀ x, M.mem x G.carrier → ∀ q : Radius M, q.small d x x
  symm : ∀ x y, M.mem x G.carrier → M.mem y G.carrier →
    ∀ q : Radius M, q.small d x y → q.small d y x
  triangle : ∀ x y z, M.mem x G.carrier → M.mem y G.carrier → M.mem z G.carrier →
    ∀ q r s : Radius M, q.sum r s → q.small d x y → r.small d y z → s.small d x z
  left : ∀ a x y, M.mem a G.carrier → M.mem x G.carrier → M.mem y G.carrier →
    ∀ q : Radius M, q.small d x y ↔ q.small d (G.prod a x) (G.prod a y)
  control : ∀ a, M.mem a G.carrier → ∀ q : Radius M, ∃ p : Radius M,
    ∀ x, M.mem x G.carrier → p.small d G.id x → q.small d G.id (turn G a x)

variable (D : GroupCode M)

def LimitTests (d U l : M.obj) :=
  ∀ x y, M.mem x D.carrier → M.mem y D.carrier → ∀ q : Radius M,
    q.small l x y ↔ Large M U (fun Y => q.small d (M.app x Y) (M.app y Y))

theorem limit_tests (a : PowerAlgebra G D W) (u : MaxFIP M W U) (d : M.obj) :
    ∃ l, LimitTests D d U l := by
  obtain ⟨Q,h,_⟩ := fractions M
  obtain ⟨P,p⟩ := M.cartesian D.carrier D.carrier
  obtain ⟨L,t⟩ := M.relate P Q (push U (M.env d))
    (fun s => ∃ x y B, s 0 = M.ordered x y ∧ M.mem B (s 2) ∧
      ∀ Y i j, M.mem Y B → M.atPair x Y i → M.atPair y Y j → Test M (s 3) i j (s 1))
    (by unfold Test; sets16410)
  change M.Rel P Q L (fun z q => ∃ x y B, z = M.ordered x y ∧ M.mem B U ∧
    ∀ Y i j, M.mem Y B → M.atPair x Y i → M.atPair y Y j → Test M d i j q) at t
  refine ⟨L,?_⟩
  intro x y hx hy q
  apply (t.2 _ _ (prod_hit p hx hy) (h.has q)).trans
  constructor
  · rintro ⟨_,_,B,e,b,c⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    exact ⟨B,b,fun _ w => test_iff.mp (c _ _ _ w
      ((a.map _ hx).2 _ (u.sub b _ w)).2 ((a.map _ hy).2 _ (u.sub b _ w)).2)⟩
  · rintro ⟨B,b,c⟩
    refine ⟨x,y,B,rfl,b,?_⟩
    intro Y i j w e f
    rw [← map_at (a.map _ hx) e,← map_at (a.map _ hy) f]
    exact test_iff.mpr (c _ w)

theorem PowerAlgebra.turn (a : PowerAlgebra G D W) (hx : M.mem x D.carrier)
    (hy : M.mem y D.carrier) {Y} (w : M.mem Y W) :
    M.app (Ground.turn D x y) Y = Ground.turn G (M.app x Y) (M.app y Y) := by
  unfold Ground.turn
  rw [a.mul _ _ (product_mem D (inverse_mem D hx) hy) hx _ w,
    a.mul _ _ (inverse_mem D hx) hy _ w,a.inv _ hx _ w]

theorem limit_pre (a : PowerAlgebra G D W) (u : MaxFIP M W U) (g : LeftGauge G t d)
    (b : ∀ x, M.mem x D.carrier → BiRegular G d U x) (m : LimitTests D d U l) :
    PreGauge D l := by
  have val {x Y} (hx : M.mem x D.carrier) (h : M.mem Y W) := ((a.map _ hx).2 _ h).1
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x y hx hy q r le c
    obtain ⟨B,v,e⟩ := (m _ _ hx hy q).mp c
    exact (m _ _ hx hy r).mpr ⟨B,v,fun _ w => g.upper _ _ (val hx (u.sub v _ w))
      (val hy (u.sub v _ w)) q r le (e _ w)⟩
  · intro x hx q
    exact (m _ _ hx hx q).mpr ⟨W,u.top,fun _ w => g.diag _ (val hx w) _⟩
  · intro x y hx hy q c
    obtain ⟨B,v,e⟩ := (m _ _ hx hy q).mp c
    exact (m _ _ hy hx q).mpr ⟨B,v,fun _ w => g.symm _ _ (val hx (u.sub v _ w))
      (val hy (u.sub v _ w)) q (e _ w)⟩
  · intro x y z hx hy hz q r s sum c e
    obtain ⟨B,v,j⟩ := ((m _ _ hx hy q).mp c).both ((m _ _ hy hz r).mp e) u
    refine (m _ _ hx hz s).mpr ⟨B,v,fun Y w => ?_⟩
    have h := u.sub v _ w
    exact g.triangle _ _ _ (val hx h) (val hy h) (val hz h) _ _ _ sum (j _ w).1 (j _ w).2
  · intro z x y hz hx hy q
    rw [m _ _ hx hy,m _ _ (product_mem D hz hx) (product_mem D hz hy)]
    have eq (Y) (w : M.mem Y W) :
        q.small d (M.app x Y) (M.app y Y) ↔ q.small d (M.app (D.prod z x) Y) (M.app (D.prod z y) Y) := by
      rw [a.mul _ _ hz hx _ w,a.mul _ _ hz hy _ w]
      exact g.left _ _ _ (val hz w) (val hx w) (val hy w) q
    constructor
    · rintro ⟨B,v,p⟩
      exact ⟨B,v,fun _ w => (eq _ (u.sub v _ w)).mp (p _ w)⟩
    · rintro ⟨B,v,p⟩
      exact ⟨B,v,fun _ w => (eq _ (u.sub v _ w)).mpr (p _ w)⟩
  · intro z hz q
    obtain ⟨r,c⟩ := (b _ hz).1 q
    refine ⟨r,fun x hx e => ?_⟩
    obtain ⟨B,v,j⟩ := c.both ((m _ _ D.unit_mem hx r).mp e) u
    refine (m _ _ D.unit_mem (turn_mem D hz hx) q).mpr ⟨B,v,fun Y w => ?_⟩
    have h := u.sub v _ w
    have p := (j _ w).2
    dsimp only at p ⊢
    rw [a.unit _ h] at p
    rw [a.unit _ h,a.turn G D hz hx h]
    exact (j _ w).1 _ (val hx h) p

end IU1796.History
