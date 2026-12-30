import FirstJump.Internal.Estimates.Claims
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Coding.Internal RR.Internal.Reading
variable {H : N M → Real M → N M → Fn M}
variable {T Z : Real M → Real M} {t : Frame M} {q : Selector M}
  {n d k : N M} {x : Real M} {a : Dyad M}
open FirstJump.Scalar.Internal FirstJump.Majorants.Internal
variable {G : Real M → Fn M} {β : Real M → Real M} {row lev : Fn M}
  {E X Y W : Real M} {ℓ : N M}
open RR.Internal RR.Internal.Cubical

variable {C : Real M → Real M} {s : Fn M}
  {Q : Γ → Selector M} {R U Y₁ Y₂ : Γ → Real M}
  {I J : Γ → N M}

open RR.Internal.Rounding

theorem formula_strip (i : Num A I) (x : RV A R) :
    D A (fun z => Strip (I z) (R z)) := by
  unfold Strip
  apply D.allN
  let j := Num.norm (V.last A)
  let r := rankD x.up j
  let w := stretchD (Num.const 1) j
  exact (w.le (Rounding.timesD r.s i.up)).and
    (w.le (Rounding.timesD (w.cut r) i.up))

/-- A single collection of open cuts. The price index already includes
the outer prefix loss. We can take the neighbourhood uniformly for every
x, so the tape needs only the scalar parameter. -/
def cut (E : Real M) (β C : Real M → Real M) (s row : Fn M)
    (ℓ k n : N M) (q : Selector M) (X : Real M) :=
  ∃ m, ∀ Y, Agree X Y m → Strip ℓ Y → ∀ x,
    Thin (claim E β C s row n q x Y) (plus q.k k)

theorem cutD {K : Γ → N M}
    (E : Real M) (b : InModel β) (c : InModel C)
    (h : Inside s) (r : Inside row) (l : Num A I) (k : Num A J) (n : Num A K)
    (q : SelectorV A Q) (w : RV A Y₁) :
    D A (fun z => cut E β C s row (I z) (J z) (K z) (Q z) (Y₁ z)) := by
  unfold cut
  apply D.exN
  apply D.allR
  let m := Num.norm (V.last A)
  let y := RV.view (V.last A.up)
  apply D.imp (agreeD w.up.up y m.up)
  apply D.imp (formula_strip l.up.up y)
  apply D.allR
  let x := RV.view (V.last A.up.up)
  let p := q.k.add k
  apply D.exR
  let v := RV.view (V.last A.up.up.up)
  apply D.and (boundD v p.up.up.up.up)
  apply D.allR
  let z := RV.view (V.last A.up.up.up.up)
  exact (claimD E b c h r n.up.up.up.up.up q.up.up.up.up.up x.up.up y.up.up.up z).imp
    (openD v.up p.up.up.up.up.up z)

theorem cut_open : Overt (cut E β C s row ℓ k n q) := by
  rintro X ⟨m,f⟩
  exact ⟨m,fun Y h => ⟨m,fun Z g => f Z (fun i j => (h i j).trans (g i j))⟩⟩

theorem cut_outside (h : ¬Strip ℓ X) : cut E β C s row ℓ k n q X := by
  apply Classical.byContradiction
  intro g
  apply h
  intro i
  apply Classical.byContradiction
  intro v
  refine g ⟨i,fun Y d y => ?_⟩
  have u := y i
  rw [←rank_agree d] at u
  exact (v u).elim

def tag (ℓ k n : N M) (q : Selector M) :=
  cp ℓ (cp k (cp n (cp q.k (cp q.l q.table))))

def PresentsCuts (E : Real M) (β C : Real M → Real M) (s row : Fn M) (B : Real M) :=
  ∀ ℓ k n q X, OpenAt B (tag ℓ k n q) X ↔ cut E β C s row ℓ k n q X

theorem code_cuts (E : Real M) (b : InModel β) (c : InModel C)
    (h : Inside s) (r : Inside row) : ∃ B, PresentsCuts E β C s row B := by
  let P := fun i w => ∀ X, InCyl X w →
    cut E β C s row (lo i) (lo (hi i)) (lo (hi (hi i)))
      ⟨lo (hi (hi (hi i))),lo (hi (hi (hi (hi i)))),hi (hi (hi (hi (hi i))))⟩ X
  have z : D (base M) (fun t => P (lo (asN M t)) (hi (asN M t))) := by
    let i := (Num.norm (V.root M)).up
    let x := RV.view (V.last (base M))
    apply D.allR
    exact (inCylD x i.hi).imp (cutD E b c h r i.lo.lo i.lo.hi.lo i.lo.hi.hi.lo
      ⟨i.lo.hi.hi.hi.lo,i.lo.hi.hi.hi.hi.lo,i.lo.hi.hi.hi.hi.hi⟩ x)
  obtain ⟨B,f⟩ := mark_set P z
  refine ⟨B,fun l k n q X => ?_⟩
  have u (w) : Mark B (tag l k n q) w ↔
      ∀ Y, InCyl Y w → cut E β C s row l k n q Y := by
    rw [f]
    simp only [P,tag,lo_cp,hi_cp]
  constructor
  · rintro ⟨w,a,t⟩
    exact (u _).mp a X t
  intro g
  obtain ⟨j,v⟩ := cut_open X g
  exact ⟨Cyl X j,(u _).mpr (fun Y y => v Y (agreeCyl y)),IU821FO.own _ _⟩

end FirstJump.Internal.Estimates
