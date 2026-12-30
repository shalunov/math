import NeemanIdentify
import NeemanChart
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6900000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {Q X Y σ κ ρ E F H l r L V T R P G : M.obj}

/-- This is equality of the small subset stocks, with no mention of
the values of either ultrapower. -/
def AgreeOn (M : ZFCModel.{0}) (X Q κ L : M.obj) :=
  ∀ f, (∀ t, M.mem t f → ∃ i x, M.mem i κ ∧ M.mem x L ∧ t = M.ordered i x) →
    (M.mem f X ↔ M.mem f Q)

theorem agrees_chart (w : LowTerms M X κ L ρ E V) (a : AgreeOn M X Q κ L) :
    LowTerms M Q κ L ρ E V := by
  intro p
  rw [w]
  have same f D (d : PartialFunctionOn M κ L f D) := a f (fun t tf => by
    obtain ⟨i,hi,rfl⟩ := d.2.map.1 _ tf
    exact ⟨_,_,d.1 _ hi,(d.2.map.2 _ hi).1,rfl⟩)
  constructor
  · rintro ⟨f,b,D,B,k,m,u,v,y,e⟩
    exact ⟨f,b,D,B,(same f D u).mp k,m,u,v,y,e⟩
  rintro ⟨f,b,D,B,k,m,u,v,y,e⟩
  exact ⟨f,b,D,B,(same f D u).mpr k,m,u,v,y,e⟩

/-- The same predecessor, the same shifted tables, and the exact
reads on the resulting transitive set. -/
structure Shifted (M : ZFCModel.{0}) (Q σ κ ρ E F T R P G : M.obj) : Prop extends
    Carrier M Q (M.app σ κ) (M.app σ ρ) (M.app σ E) (M.app σ F) T R P G where
  quotient : ∃ U q μ, Classes M (M.app σ F) T U q μ ∧ InternallyWellFounded M U μ ∧
    ∃ b, M.Map b U P ∧ M.Onto b U P ∧ M.InjOn b U ∧
      (∀ x y, M.mem x U → M.mem y U → (M.mem (M.app b x) (M.app b y) ↔ M.atPair μ x y)) ∧
      ∀ p, M.mem p T → M.app G p = M.app b (M.app q p)
  exactRead : ∀ p v, M.mem p T → M.mem v T →
    (M.app G p = M.app G v ↔ ShortExtenderRead M (M.app σ F) p v true) ∧
    (M.mem (M.app G p) (M.app G v) ↔ ShortExtenderRead M (M.app σ F) p v false)

theorem actual_shifted_carrier (issuer : Elementary M Y X σ)
    (ky : M.mem κ Y) (ry : M.mem ρ Y) (ey : M.mem E Y) (fy : M.mem F Y) (hy : M.mem H Y)
    (cube : Cube M (M.app σ κ) (M.app σ ρ) (M.app σ E) (M.app σ F) (M.app σ H))
    (rect : Rectangles M Q (M.app σ κ) (M.app σ E) (M.app σ F))
    (dom : TestDomain M Q (M.app σ κ) (M.app σ F))
    (dec : Decoder M Q (M.app σ κ) (M.app σ ρ) (M.app σ E) (M.app σ F) l r)
    (h : Local M Q) (bounds : Bounds M Q) (kq : M.mem (M.app σ κ) Q)
    (cc : PairFiber M (M.app σ κ) (M.app σ ρ) (M.app σ F)) :
    M.mem (M.app σ κ) X ∧ M.mem (M.app σ ρ) X ∧ M.mem (M.app σ E) X ∧
    M.mem (M.app σ F) X ∧ M.mem (M.app σ H) X ∧
    ∃ T R P G, Shifted M Q σ κ ρ E F T R P G := by
  obtain ⟨_,_,_,_,c⟩ := actual_carrier Q (M.app σ E) cc
  obtain ⟨_,_,_,v⟩ := classes c.terms cube rect dom dec h bounds kq
  obtain ⟨j,k⟩ := c.identify v
  exact ⟨(issuer.1.2 _ ky).1,(issuer.1.2 _ ry).1,(issuer.1.2 _ ey).1,(issuer.1.2 _ fy).1,
    (issuer.1.2 _ hy).1,_,_,_,_,c,⟨_,_,_,v,c.quotient_founded v,j⟩,k⟩

end IU13B1.Neeman
