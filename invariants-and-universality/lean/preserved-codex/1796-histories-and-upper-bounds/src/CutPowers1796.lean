import RationalPowerTest1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q T U R x p : M.obj}

/-- The strict cut p > 2, witnessed inside this model. -/
def AboveTwo (M : ZFCModel.{0}) (p : M.obj) :=
  ∃ c, Strict (twoRadius M) c ∧ ¬M.mem (frac c) p

/-- With the base bounded above by a, both ends of the exponent
    interval are tested. This handles bases on either side of one. -/
def Bracket (M : ZFCModel.{0}) (U p x : M.obj) (w : Radius M) :=
  ∃ a b c : Radius M, M.mem (frac a) x ∧ M.mem (frac b) p ∧ ¬M.mem (frac c) p ∧
    RootTest M U a b w ∧ RootTest M U a c w

def BracketCode (M : ZFCModel.{0}) (Q U p x w : M.obj) :=
  ∃ a b c, M.mem a x ∧ M.mem b p ∧ M.mem c Q ∧ ¬M.mem c p ∧
    RootCode M U a b w ∧ RootCode M U a c w

theorem dBracket (M : ZFCModel.{0}) (Q U p x w : Nat) :
    M.D (fun s => BracketCode M (s Q) (s U) (s p) (s x) (s w)) := by
  unfold BracketCode
  repeat first | apply dRoot | apply D.atom | apply D.neg | apply D.both | apply D.some

theorem bracket_iff (q : Fractions M Q) (u : RowPowers M Q T U) (hp : UpperCut M Q p)
    (hx : UpperCut M Q x) (w : Radius M) :
    BracketCode M Q U p x (frac w) ↔ Bracket M U p x w := by
  constructor
  · rintro ⟨a,b,c,h,k,l,n,s,t⟩
    obtain ⟨d,rfl⟩ := (q _).mp (hx.sub _ h)
    obtain ⟨e,rfl⟩ := (q _).mp (hp.sub _ k)
    obtain ⟨f,rfl⟩ := (q _).mp l
    exact ⟨d,e,f,h,k,n,(root_iff q u _ _ _).mp s,(root_iff q u _ _ _).mp t⟩
  · rintro ⟨a,b,c,h,k,n,s,t⟩
    exact ⟨_,_,_,h,k,q.has c,n,(root_iff q u _ _ _).mpr s,(root_iff q u _ _ _).mpr t⟩

def PowerCut (M : ZFCModel.{0}) (U p x z : M.obj) :=
  ∀ r : Radius M, M.mem (frac r) z ↔ ∃ w, Strict w r ∧ Bracket M U p x w

theorem power_cut (q : Fractions M Q) (u : RowPowers M Q T U) (hp : UpperCut M Q p)
    (h : AboveTwo M p) (hx : UpperCut M Q x) :
    ∃ z, UpperCut M Q z ∧ PowerCut M U p x z := by
  obtain ⟨L,d⟩ := M.cut Q (push Q (push U (push p (M.env x))))
    (fun s => BracketCode M (s 1) (s 2) (s 3) (s 4) (s 0)) (by apply dBracket)
  have v (w : Radius M) : M.mem (frac w) L ↔ Bracket M U p x w :=
    (d _).trans ((and_iff_right (q.has w)).trans (bracket_iff q u hp hx w))
  obtain ⟨a,ha⟩ := hx.finite
  obtain ⟨b,hb⟩ := hp.finite
  obtain ⟨c,_,hc⟩ := h
  obtain ⟨w,lo,hi⟩ := common_root_bound q u a b c
  obtain ⟨z,zr,e⟩ := round_bounds q (L := L) (fun _ i => ((d _).mp i).1)
    ⟨w,(v _).mpr ⟨a,b,c,ha,hb,hc,lo,hi⟩⟩
  refine ⟨z,zr,fun r => (e _).trans ?_⟩
  exact exists_congr (fun b => and_congr_right (fun _ => v b))

def PowerEntry (M : ZFCModel.{0}) (Q U p x z : M.obj) :=
  ∀ r, M.mem r Q → (M.mem r z ↔ ∃ w, M.mem w Q ∧ Ground.Below M w r ∧
    ¬Ground.Below M r w ∧ BracketCode M Q U p x w)

theorem power_graph (q : Fractions M Q) (u : RowPowers M Q T U)
    (line : CutLine M Q R) (hp : M.mem p R) (h : AboveTwo M p) :
    ∃ f, M.Map f R R ∧ ∀ x, M.mem x R → PowerCut M U p x (M.app f x) := by
  obtain ⟨H,b⟩ := M.relate R R (push Q (push U (M.env p)))
    (fun s => PowerEntry M (s 2) (s 3) (s 4) (s 0) (s 1))
    (by
      unfold PowerEntry
      repeat first | apply dBracket | apply dBelow | apply D.atom | apply D.neg | apply D.iff |
        apply D.imp | apply D.both | apply D.some | apply D.every)
  change M.Rel R R H (PowerEntry M Q U p) at b
  have e (x) (hx : M.mem x R) (z : M.obj) : PowerEntry M Q U p x z ↔ PowerCut M U p x z := by
    have k (r : Radius M) : (∃ w, M.mem w Q ∧ Ground.Below M w (frac r) ∧
        ¬Ground.Below M (frac r) w ∧ BracketCode M Q U p x w) ↔
        ∃ w, Strict w r ∧ Bracket M U p x w := by
      constructor
      · rintro ⟨w,hw,l,n,t⟩
        obtain ⟨s,rfl⟩ := (q _).mp hw
        exact ⟨s,⟨below_iff.mp l,fun i => n (below_iff.mpr i)⟩,
          (bracket_iff q u ((line _).mp hp) ((line _).mp hx) s).mp t⟩
      · rintro ⟨w,⟨l,n⟩,t⟩
        exact ⟨_,q.has w,below_iff.mpr l,fun i => n (below_iff.mp i),
          (bracket_iff q u ((line _).mp hp) ((line _).mp hx) w).mpr t⟩
    refine ⟨fun g r => (g _ (q.has r)).trans (k r),?_⟩
    intro g i hi
    obtain ⟨r,rfl⟩ := (q _).mp hi
    exact (g _).trans (k r).symm
  obtain ⟨f,m,v⟩ := ZFCModel.select b (fun x hx => by
    obtain ⟨z,hz,g⟩ := power_cut q u ((line _).mp hp) h ((line _).mp hx)
    exact ⟨z,(line _).mpr hz,(e _ hx _).mpr g⟩)
  exact ⟨f,m,fun _ hx => (e _ hx _).mp (v _ hx)⟩

end IU1796.History
