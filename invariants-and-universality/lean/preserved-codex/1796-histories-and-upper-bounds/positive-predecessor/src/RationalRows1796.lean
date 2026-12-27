import LeftGauge1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

/-- Positive fractions are unreduced ordered pairs inside the model. -/
def frac (q : Radius M) := M.ordered q.num q.den

def Fractions (M : ZFCModel.{0}) (Q : M.obj) : Prop :=
  ∀ u, M.mem u Q ↔ ∃ q : Radius M, frac q = u

theorem fractions (M : ZFCModel.{0}) : ∃ Q, Fractions M Q ∧ M.AtMost Q M.omega := by
  obtain ⟨P,p⟩ := M.cartesian M.omega M.omega
  obtain ⟨Q,c⟩ := M.cut P (M.env M.empty)
    (fun s => ∃ x y, s 0 = M.ordered x y ∧ x ≠ s 1 ∧ y ≠ s 1) (by sets16410)
  refine ⟨Q,fun u => ⟨?_,?_⟩,ZFCModel.trans (sub_bound (b := P)
    (fun _ h => ((c _).mp h).1)) (M.omega_square p)⟩
  · intro h
    obtain ⟨hp,x,y,e,hx,hy⟩ := (c _).mp h
    obtain ⟨a,b,ha,hb,r⟩ := (p _).mp hp
    change u = M.ordered x y at e
    obtain ⟨rfl,rfl⟩ := ordered_inj (e.symm.trans r)
    exact ⟨⟨x,y,ha,hb,hx,hy⟩,e.symm⟩
  · rintro ⟨q,rfl⟩
    exact (c _).mpr ⟨(p _).mpr ⟨_,_,q.numNat,q.denNat,rfl⟩,_,_,rfl,q.numPos,q.denPos⟩

theorem Fractions.has {Q : M.obj} (h : Fractions M Q) (q : Radius M) : M.mem (frac q) Q :=
  (h _).mpr ⟨q,rfl⟩

def Test (M : ZFCModel.{0}) (d x y u : M.obj) :=
  ∃ z, z = M.ordered x y ∧ M.atPair d z u

theorem test_iff {d x y : M.obj} {q : Radius M} :
    Test M d x y (frac q) ↔ q.small d x y :=
  ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨_,rfl,h⟩⟩

def ExactBalls (G : GroupCode M) (d F : M.obj) : Prop :=
  ∀ x, M.mem x G.carrier → ∀ q : Radius M, ∀ y,
    M.mem y (M.app F (M.ordered x (frac q))) ↔ M.mem y G.carrier ∧ q.small d x y

def Modulus (G : GroupCode M) (d L : M.obj) : Prop :=
  ∀ a, M.mem a G.carrier → ∀ q : Radius M, ∃ r : Radius M,
    M.app L (M.ordered a (frac q)) = frac r ∧
    ∀ x, M.mem x G.carrier → r.small d G.id x → q.small d G.id (turn G a x)

variable {Q P d : M.obj}
theorem all_balls (g : LeftGauge G t d) (h : Fractions M Q)
    (p : M.Product G.carrier Q P) :
    ∃ F, M.Map F P t ∧ ExactBalls G d F := by
  obtain ⟨r,c⟩ := M.relate P t (push G.carrier (M.env d))
    (fun s => ∃ x u, s 0 = M.ordered x u ∧ ∀ y, M.mem y (s 1) ↔
      M.mem y (s 2) ∧ Test M (s 3) x y u) (by unfold Test; sets16410)
  change M.Rel P t r (fun z V => ∃ x u, z = M.ordered x u ∧ ∀ y, M.mem y V ↔
    M.mem y G.carrier ∧ Test M d x y u) at c
  obtain ⟨F,m,v⟩ := ZFCModel.select c (fun z hz => by
    obtain ⟨x,u,hx,hu,rfl⟩ := (p _).mp hz
    obtain ⟨q,rfl⟩ := (h _).mp hu
    obtain ⟨W,hw,read⟩ := g.balls _ hx q
    exact ⟨W,hw,x,_,rfl,fun y => (read y).trans (and_congr_right' test_iff.symm)⟩)
  refine ⟨F,m,fun x hx q => ?_⟩
  obtain ⟨_,_,e,read⟩ := v _ ((p _).mpr ⟨x,_,hx,h.has q,rfl⟩)
  obtain ⟨rfl,rfl⟩ := ordered_inj e
  exact fun y => (read y).trans (and_congr_right' test_iff)

def Control (M : ZFCModel.{0}) (A e m i d a u v : M.obj) : Prop :=
  ∀ x y z w, M.mem x A → Test M d e x v → M.atPair i a y →
    Mult M m y x z → Mult M m z a w → Test M d e w u

theorem control_iff {a : M.obj} (ha : M.mem a G.carrier) (q r : Radius M) :
    Control M G.carrier G.id G.mul G.inv d a (frac q) (frac r) ↔
      ∀ x, M.mem x G.carrier → r.small d G.id x → q.small d G.id (turn G a x) := by
  constructor
  · intro h x hx e
    exact test_iff.mp (h x _ _ _ hx (test_iff.mpr e) (G.unary.2 _ ha).2
      ((mult_iff G (inverse_mem G ha) hx).mpr rfl)
      ((mult_iff G (product_mem G (inverse_mem G ha) hx) ha).mpr rfl))
  · intro h x y z w hx e ay xy za
    have j : G.inverse a = y := map_at G.unary ay
    subst y
    obtain rfl := (mult_iff G (inverse_mem G ha) hx).mp xy
    obtain rfl := (mult_iff G (product_mem G (inverse_mem G ha) hx) ha).mp za
    exact test_iff.mpr (h x hx (test_iff.mp e))

/-- A single actual graph chooses a one-test conjugation modulus for all
    points and all positive rational output tests simultaneously. -/
theorem all_moduli (g : LeftGauge G t d) (h : Fractions M Q)
    (p : M.Product G.carrier Q P) : ∃ L, M.Map L P Q ∧ Modulus G d L := by
  let env := push G.carrier (push G.id (push G.mul (push G.inv (M.env d))))
  obtain ⟨r,c⟩ := M.relate P Q env (fun s => ∃ a u, s 0 = M.ordered a u ∧
    Control M (s 2) (s 3) (s 4) (s 5) (s 6) a u (s 1)) (by unfold Control Mult Test; sets16410)
  change M.Rel P Q r (fun z v => ∃ a u, z = M.ordered a u ∧
    Control M G.carrier G.id G.mul G.inv d a u v) at c
  obtain ⟨L,m,v⟩ := ZFCModel.select c (fun z hz => by
    obtain ⟨a,u,ha,hu,rfl⟩ := (p _).mp hz
    obtain ⟨q,rfl⟩ := (h _).mp hu
    obtain ⟨w,f⟩ := conjugacy G g ha q
    exact ⟨_,h.has w,a,_,rfl,(control_iff G ha q w).mpr f⟩)
  refine ⟨L,m,fun a ha q => ?_⟩
  have key := (p _).mpr ⟨a,_,ha,h.has q,rfl⟩
  obtain ⟨w,e⟩ := (h _).mp (m.2 _ key).1
  obtain ⟨_,_,eq,ctrl⟩ := v _ key
  obtain ⟨rfl,rfl⟩ := ordered_inj eq
  rw [← e] at ctrl
  exact ⟨w,e.symm,(control_iff G ha q w).mp ctrl⟩

end IU1796.Ground
