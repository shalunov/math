import FirstJump.Internal.Estimates.Frame

/-! Sum over all histories with the same selector held fixed. P is applied
before entering the fresh block. A blank or a discarded cell contributes zero. -/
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
open RR.Internal.Rounding
open FirstJump.Coding.Internal
variable {H : N M → Real M → N M → Fn M}

def Kernel (M : Model.{u}) := Real M → Real M → Fn M
def KernelD (φ : Kernel M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {X Y}, RV A X → RV A Y →
    FnV A (fun z => φ (X z) (Y z))

namespace Frame
variable {t : Frame M} {P : Real M → Prop} {T : Real M → Real M}
    {q : Selector M} {φ ψ : Kernel M} {L : N M} {f : Fn M}

def entry (t : Frame M) (P : Real M → Prop) (φ : Kernel M) (i j s : N M) :=
  let r := point t.cr i
  let y := point t.ct s
  if P (join r y) then φ r y (t.addr (t.v r) j) else 0

def history (t : Frame M) (P : Real M → Prop) (L : N M) (φ : Kernel M) (i j : N M) :=
  if t.D (point t.cr i) then stretch (sigma t.J (t.entry P φ i j)) L else 0

theorem Legal.entryD {I J S : Γ → N M}
    (h : t.Legal T q) (p : Region M P) (g : KernelD φ)
    (i : Num A I) (j : Num A J) (s : Num A S) :
    Num A (fun z => t.entry P φ (I z) (J z) (S z)) :=
  let r := pointD t.cr i
  let y := pointD t.ct s
  Num.cond (p (r.join y)) ((g r y).call (h.code.defn (h.decode.measured r) j)) (Num.const _)

theorem Legal.entry_in (h : t.Legal T q) (p : Region M P) (g : KernelD φ)
    (i j : N M) : Inside (t.entry P φ i j) :=
  graph_exists (h.entryD p g (Num.const _) (Num.const _) (Num.norm (V.root M)))

theorem Legal.histD (h : t.Legal T q) (p : Region M P) (g : KernelD φ) (L : N M) :
    Matrix (t.history P L φ) := by
  intro Γ A I J i j
  have w := sigmaD (F:=fun z => t.entry P φ (I z) (J z)) (Num.const t.J)
    (h.entryD p g i.up j.up (Num.norm (V.last A)))
  exact Num.cond (h.decode.region (pointD t.cr i)) (stretchD w (Num.const L)) (Num.const 0)

theorem Legal.credit (h : t.Legal T q) (p : Region M P) (g : KernelD φ) (u : KernelD ψ)
    (w : ∀ r y k, φ r y k ≤ plus (ψ r y k) (f k)) (L i j : N M) :
    t.history P L φ i j ≤ plus (t.history P L ψ i j)
      (env t.cr t.D t.v (t.scaled L f) i j) := by
  unfold history env scaled
  by_cases d : t.D (point t.cr i)
  · rw [ite_eq_left d,ite_eq_left d,ite_eq_left d,←stretch_add]
    apply stretch_mono
    let k := t.addr (t.v (point t.cr i)) j
    have a := h.entry_in p g i j
    have b := h.entry_in p u i j
    have e := sigma_mono (n:=t.J) a (inside_add b (inside_const (f k))) (by
      intro s _
      unfold entry
      dsimp only
      by_cases m : P (join (point t.cr i) (point t.ct s))
      · rw [ite_eq_left m,ite_eq_left m]
        exact w _ _ _
      rw [ite_eq_right m]
      exact zle _)
    rw [sigma_add b (inside_const _)] at e
    have v : sigma t.J (fun _ => f k) = stretch (f k) t.ct.width :=
      (congrArg (fun m => sigma m (fun _ => f k)) (coins_eq t.ct)).trans (sum_const _ _)
    rw [v] at e
    exact e
  rw [ite_eq_right d]
  exact zle _

theorem Legal.initial (h : t.Legal T q) (p : Region M P) (g : KernelD φ)
    (w : ∀ r y k, φ r y k ≤ f k) (L i j : N M) :
    t.history P L φ i j ≤ env t.cr t.D t.v (t.scaled L f) i j := by
  unfold history env scaled
  by_cases d : t.D (point t.cr i)
  · rw [ite_eq_left d,ite_eq_left d]
    apply stretch_mono
    let k := t.addr (t.v (point t.cr i)) j
    have e := sigma_mono (n:=t.J) (h.entry_in p g i j) (inside_const (f k)) (by
      intro s _
      unfold entry
      dsimp only
      split
      · exact w _ _ _
      exact zle _)
    exact ll e (.inl ((congrArg (fun m => sigma m (fun _ => f k)) (coins_eq t.ct)).trans
      (sum_const _ _)))
  rw [ite_eq_right d]
  exact zle _

end Frame

end FirstJump.Internal.Estimates
