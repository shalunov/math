import FirstJump.Internal.Estimates.History

/-! Specialize the receiver to the actual pre- and post-sample columns.
The choice of approximation precision can depend on the requested point.
All constants in the comparisons are fixed before that choice. -/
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
variable {T : Real M → Real M} {q : Selector M} {P : Real M → Prop}
    {d n L k : N M} {x : Real M} {a b : Dyad M}

theorem postD (h : GridDef H) (d n k : N M) (x : Real M) :
    KernelD (positive H d n k x) := by
  intro Γ A X Y r t
  have z : Vary A (fun i => nextTape (Coding.Internal.plan H) d x (X i) (Y i)) :=
    vdD (FnV.fixed (clock h).inside) (Num.const _) (RV.const _)
      (r.up.up.join (extD t.up.up (Num.const _) (Num.const _) (Num.norm (V.last A.up))))
  exact Coding.Internal.rowsD h z (Num.const _) (Num.const _) (Num.const _)

theorem preD (h : GridDef H) (d n k : N M) (x : Real M) :
    KernelD (negative H d n k x) :=
  fun r t => Coding.Internal.rowsD h
    (sameD (vdD (FnV.fixed (clock h).inside) (Num.const _) (RV.const _) (r.join t)))
    (Num.const _) (Num.const _) (Num.const _)

def first (H : N M → Real M → N M → Fn M) (d n k : N M) (x r t : Real M) :=
  H n (vd (Coding.Internal.plan H) d x (join r t)) k

theorem firstD (h : GridDef H) (d n k : N M) (x : Real M) : KernelD (first H d n k x) :=
  fun r t => h (Num.const _) (vdD (FnV.fixed (clock h).inside) (Num.const _)
    (RV.const _) (r.join t)) (Num.const _)

namespace Frame

def score (t : Frame M) (P : Real M → Prop) (q : Selector M) (L w : N M)
    (φ : Kernel M) :=
  sample t.cr t.cu (plus t.level (plus w t.ct.width)) q (t.history P L φ)

def Fits (t : Frame M) (H : N M → Real M → N M → Fn M) (d : N M) :=
  t.ct.width = pos (Coding.Internal.plan H) d ∧
  ev (pos (Coding.Internal.plan H) d) ≤ t.cr.width

end Frame

def StepGrid (H : N M → Real M → N M → Fn M) (T : Real M → Real M)
    (P : Real M → Prop) (q : Selector M) (L d n : N M) (x : Real M) (a b : Dyad M) :=
  ∀ k, ∃ t : Frame M, k ≤ t.level ∧ t.Legal T q ∧ t.Fits H d ∧
    Close a (t.score P q L (width (Coding.Internal.plan H) d)
      (positive H d n t.level x)) (Dyad.unit (S d)) ∧
    Close b (t.score P q L (width (Coding.Internal.plan H) d)
      (negative H d n t.level x)) (Dyad.unit (S d))

def StartGrid (H : N M → Real M → N M → Fn M) (T : Real M → Real M)
    (P : Real M → Prop) (q : Selector M) (L d n : N M) (x : Real M) (a : Dyad M) :=
  ∀ k, ∃ t : Frame M, k ≤ t.level ∧ t.Legal T q ∧ t.Fits H d ∧
    Close a (t.score P q L 0 (first H d n t.level x)) (Dyad.unit n)

theorem StepGrid.change (h : Majorant H) (p : Region M P)
    (u : StepGrid H T P q L d n x a b) : Change T q d (pow L) a b := by
  obtain ⟨k,e⟩ := change_cost h d n
  obtain ⟨t,v,g,_,r,l⟩ := u k
  let m := envelope H d n t.level
  let w := width (Coding.Internal.plan H) d
  let φ := positive H d n t.level x
  let ψ := negative H d n t.level x
  have f : KernelD φ := postD h.internal _ _ _ _
  have y : KernelD ψ := preD h.internal _ _ _ _
  refine ⟨t.toTable L w m,g.table (envelope_in h.internal _ _ _) (e _ v) _,
    t.history P L φ,t.history P L ψ,g.histD p f _,g.histD p y _,⟨?_,?_⟩,r,l⟩
  · intro i j _ _
    exact g.credit p f y (f:=m) (fun α β i =>
      ll (to_distance _ _) (monoR _ (envelope_point h.internal d n t.level i x α β))) L i j
  intro i j _ _
  apply g.credit p y f (f:=m) _ L i j
  intro α β i
  refine ll (to_distance _ _) (monoR _ ?_)
  rw [distance_symm]
  exact envelope_point h.internal _ _ _ _ x α β

theorem StartGrid.initial (h : Majorant H) (p : Region M P)
    (u : StartGrid H T P q L d n x a) :
    Initial T q n (stretch (states H d) L) a := by
  obtain ⟨k,e⟩ := initial_cost h d n
  obtain ⟨t,v,g,_,r⟩ := u k
  let m := startRow H d n t.level
  let φ := first H d n t.level x
  have f : KernelD φ := firstD h.internal _ _ _ _
  exact ⟨t.toTable L 0 m,g.table (start_in h.internal _ _ _) (e _ v) _,
    t.history P L φ,g.histD p f _,fun i j _ _ => g.initial p f (f:=m)
      (fun α β i => start_point h.internal d n t.level i x α β) L i j,r⟩

end FirstJump.Internal.Estimates
