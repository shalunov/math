import MartinLR.Weighted.Widths
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}
open Shift
variable {P : Real M → N M} {F U : Process M} {c₀ : Coins m} {k₀ d₀ : N M}

def Q (c : Coins m) (U : Process M) (n k d : N M) :=
  widthCost (allWidths c U n k (plus d c.width)) n

theorem FiniteLaw.union (a : FiniteLaw c₀ F U n k₀ d₀)
    (r : Real M) (e : s ≤ n) :
    stretch (allWidths c₀ U n k₀ (plus d₀ c₀.width) s r) (ev (IU823FO.cut n s)) ≤
      Q c₀ U n k₀ d₀ r :=
  width_term (widthsD _ a.encoded _ _ _) r e

theorem FiniteLaw.mean (a : FiniteLaw c₀ F U n k₀ d₀)
    (p : Measured P) (w : Window n P) :
    dot c₀ (Q c₀ U n k₀ d₀) P ≤ stretch (times (ev (three M)) (Energy.mass c₀ P)) (ev n) := by
  rw [ev,add_times]
  exact dyadic_width c₀ p (widthsD _ a.encoded _ _ _) (fun i _ => a.conditional p w i)

abbrev Rows (M : Model.{u}) := N M → Process M
def rowCodes (A : Rows M) :=
  ∀ {Γ : Type u} {Δ : Ctx M Γ} {I J : Γ → N M} {X : Γ → Real M},
    Num Δ I → Num Δ J → RV Δ X → Num Δ (fun z => A (I z) (J z) (X z))

variable {K D₀ : Fn M} {A₀ T : Rows M} {e : N M} {L : Real M → Table M}

def seriesQ (c : Coins m) (A : Rows M) (K D₀ : Fn M) (n : N M) :=
  Q c (A n) n (K n) (D₀ n)

theorem candidateD {v n j l d w : Γ → N M}
    (y : Num A v) (t : Num A n) (a : Num A j) (b : Num A l) (c : Num A d) (r : Num A w) :
    D A (fun z => candidate (look (v z)) (n z) (j z) (l z) (d z) (w z)) := by
  let p := ident (o:=Null M)
  have h := candidatePC p.left p.right.left p.right.right.left p.right.right.right.left
    p.right.right.right.right.left p.right.right.right.right.right
  simpa only [lo_cp,hi_cp] using h.localPred (y.cp (t.cp (a.cp (b.cp (c.cp r)))))

theorem seriesD (c : Coins m) (u : rowCodes A₀) (k : Inside K) (d : Inside D₀) :
    Scalar (seriesQ c A₀ K D₀) := by
  intro Γ A i x b r
  let t := Num.norm (V.last A)
  let w := Num.norm (V.last A.up)
  let l := Num.norm (V.last A.up.up)
  let z := b.up.cut t
  let p := (FnV.fixed k).call b
  let q := ((FnV.fixed d).call b).add (Num.const c.width)
  let W := fun z => allWidths c (A₀ (i z)) (i z) (K (i z)) (plus (D₀ (i z)) c.width)
  apply sigmaD (F:=fun z j => dyadicTerm (W z) (i z) j (x z)) b.s
  apply timesD (powD (z.add z))
  let H := fun z j => lists (A₀ (i z)) (i z) (K (i z)) (plus (D₀ (i z)) c.width) j
  apply sigmaD (F:=fun z : Γ × M.obj => fun j =>
    encountered c (i z.1) (H z.1 (asN M z.2)) j (x z.1)) (lastD b.up).s
  apply Num.cond (p:=fun z : (Γ × M.obj) × M.obj =>
    ever c (i z.1.1) (H z.1.1 (asN M z.1.2) (asN M z.2)) (x z.1.1)) _ (Num.const _) (Num.const _)
  exact D.exN ((b.up.up.up.le l).and ((l.le (Num.const c.width)).and
    (candidateD (u b.up.up.up l r.up.up.up) b.up.up.up (powD t.up.up) p.up.up.up q.up.up.up w.up)))

/-- Conditional three-j and six bounds summed with any allowed price
system. Denominators are m for integration, 2^(2h) for Q and 2^s for
the prices. No post-return input is available to the weights. -/
theorem integrated_width (c : Coins m) (u : rowCodes A₀) (k : Inside K) (d : Inside D₀)
    (a : ∀ n, n < h → FiniteLaw c (T n) (A₀ n) n (K n) (D₀ n))
    (v : Observer X L e) (s : N M) :
    Energy.mass c (partialSum (charged (padded (seriesQ c A₀ K D₀) h) (weights L s)) h) ≤
      times (stretch (ev (three M)) (ev h)) (times m (pow s)) :=
  width_system (P:=weights L s) c (seriesD c u k d) (v.measurable s)
    (fun i b => (a i b).mean (Scalar.row (v.measurable s) i) (v.prior s i))
    (fun r => (v.semi r).bound h s)

end MartinLR.Weighted
