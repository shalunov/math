import InternalCuts1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R A L x y : M.obj}

theorem flip_product {A B C D : M.obj} (a : M.Product A B C) (b : M.Product B A D) :
    M.AtMost C D := by
  obtain ⟨L,h⟩ := M.relate C D (M.env C)
    (fun s => ∃ x y, s 0 = M.ordered x y ∧ s 1 = M.ordered y x) (by sets16410)
  apply disjoint_codes h
  · intro z hz
    obtain ⟨x,y,hx,hy,rfl⟩ := (a _).mp hz
    exact ⟨_,prod_hit b hy hx,x,y,rfl,rfl⟩
  · rintro _ _ _ _ _ _ ⟨x,y,rfl,rfl⟩ ⟨v,w,rfl,e⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    rfl

def reciprocal (a : Radius M) : Radius M :=
  ⟨a.den,a.num,a.denNat,a.numNat,a.denPos,a.numPos⟩

theorem reverse_le {a b : Radius M} (h : a.le b) : (reciprocal b).le (reciprocal a) := by
  obtain ⟨C,D,u,v,s⟩ := h
  obtain ⟨A,l⟩ := M.cartesian b.den a.num
  obtain ⟨B,r⟩ := M.cartesian a.den b.num
  exact ⟨A,B,l,r,ZFCModel.trans (flip_product l u) (ZFCModel.trans s (flip_product v r))⟩

theorem greater_fraction (a : Radius M) : ∃ b, Strict a b := by
  obtain ⟨b,h,n⟩ := smaller_radius (reciprocal a)
  exact ⟨reciprocal b,reverse_le h,fun e => n (reverse_le e)⟩

/-- Strict rounding of any nonempty set of positive rational upper bounds. -/
def RoundedBounds (M : ZFCModel.{0}) (L x : M.obj) :=
  ∀ b : Radius M, M.mem (frac b) x ↔ ∃ a, Strict a b ∧ M.mem (frac a) L

theorem round_bounds (q : Fractions M Q) (s : M.sub L Q)
    (t : ∃ a : Radius M, M.mem (frac a) L) :
    ∃ x, UpperCut M Q x ∧ RoundedBounds M L x := by
  obtain ⟨x,k⟩ := M.cut Q (M.env L)
    (fun z => ∃ d, M.mem d (z 1) ∧ Ground.Below M d (z 0) ∧ ¬Ground.Below M (z 0) d)
    (by repeat first | apply dBelow | apply D.atom | apply D.neg | apply D.both | apply D.some)
  have v : RoundedBounds M L x := by
    intro b
    rw [k]
    constructor
    · rintro ⟨_,u,h,l,n⟩
      obtain ⟨a,rfl⟩ := (q _).mp (s _ h)
      exact ⟨_,⟨below_iff.mp l,fun p => n (below_iff.mpr p)⟩,h⟩
    · rintro ⟨a,l,h⟩
      exact ⟨q.has b,_,h,below_iff.mpr l.1,fun p => l.2 (below_iff.mp p)⟩
  refine ⟨x,⟨fun _ h => ((k _).mp h).1,?_,?_,?_⟩,v⟩
  · obtain ⟨a,h⟩ := t
    obtain ⟨b,hb⟩ := greater_fraction a
    exact ⟨b,(v _).mpr ⟨a,hb,h⟩⟩
  · intro a b l h
    obtain ⟨c,m,w⟩ := (v _).mp h
    exact (v _).mpr ⟨c,m.right l,w⟩
  · intro b h
    obtain ⟨a,l,w⟩ := (v _).mp h
    obtain ⟨c,d,e⟩ := l.between
    exact ⟨c,e,(v _).mpr ⟨a,d,w⟩⟩

def CutSup (M : ZFCModel.{0}) (Q A x : M.obj) :=
  UpperCut M Q x ∧ (∀ y, M.mem y A → M.sub x y) ∧
    ∀ z, UpperCut M Q z → (∀ y, M.mem y A → M.sub z y) → M.sub z x

/-- Suprema use membership in the same model, even for nonstandard omega. -/
theorem cut_sup (q : Fractions M Q) (h : UpperCut M Q y)
    (real : ∀ z, M.mem z A → UpperCut M Q z) (upper : ∀ z, M.mem z A → M.sub y z) : ∃ x, CutSup M Q A x := by
  obtain ⟨L,d⟩ := M.cut Q (M.env A)
    (fun u => ∀ z, M.mem z (u 1) → M.mem (u 0) z) (by sets16410)
  change ∀ i, M.mem i L ↔ M.mem i Q ∧ ∀ z, M.mem z A → M.mem i z at d
  obtain ⟨a,t⟩ := h.finite
  obtain ⟨x,b,c⟩ := round_bounds q (L := L) (fun _ e => ((d _).mp e).1)
    ⟨a,(d _).mpr ⟨q.has a,fun _ e => upper _ e _ t⟩⟩
  refine ⟨x,b,?_,?_⟩
  · intro z hz i hi
    obtain ⟨r,rfl⟩ := (q _).mp (b.sub _ hi)
    obtain ⟨s,l,p⟩ := (c _).mp hi
    exact (real _ hz).upper s r l.1 (((d _).mp p).2 z hz)
  · intro z g k i hi
    obtain ⟨r,rfl⟩ := (q _).mp (g.sub _ hi)
    obtain ⟨s,l,p⟩ := g.round r hi
    exact (c _).mpr ⟨s,l,(d _).mpr ⟨q.has s,fun _ e => k _ e _ p⟩⟩

end IU1796.History
