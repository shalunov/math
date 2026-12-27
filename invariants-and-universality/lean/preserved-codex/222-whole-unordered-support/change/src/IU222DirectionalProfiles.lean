import IU222DifferenceTransport
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Directions
open IU863.Labels.Walsh (toggleBit toggled toggleD)
set_option maxHeartbeats 8000000
variable {d n i j p q k b : N M} {s t r u v w x C E : Real M} {G : M.obj}
    {R : Real M → Real M → Prop} {F : Real M → N M → N M → Prop}


variable {T : N M → Real M → N M} {f g : Fn M} {a z : N M}

/-- A digit profile on the original input, with an original label
and an offset. It uses the accepted independent prefix for that label. -/
def profile (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d z j i : N M) (r v : Real M) :=
  digitScore (Domain k f n E) (residual k) (observe k f (received G T))
    b d z j (displaced b d j r v) (install (f i) r)

def price (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d a z i : N M) (v w : Real M) (j : N M) (r : Real M) :=
  square (gap (profile k f G E n T b d z j i r v)
    (profile k f G E n T b d z j (liftLabel G n a i r) (act a r) w))

theorem profileD (h : Chart k f) (G : M.obj) (E : Real M) (n : N M)
    (t : Indices M T) (b d : N M) {z j i : Γ → N M} {r v : Γ → Real M}
    (l : Num A z) (m : Num A j) (u : Num A i) (a : RV A r) (y : RV A v) :
    Num A (fun s => profile k f G E n T b d (z s) (j s) (i s) (r s) (v s)) :=
  scoreD (domainD h n E) (residualD k) (observeD h (receivedD G t)) _ _ l m
    (displacedD _ _ m a y) (installD ((FnV.fixed h.1).call u) a)

theorem priceD (h : Chart k f) (G : M.obj) (E : Real M) (n : N M)
    (t : Indices M T) (b d a z i : N M) (v w : Real M) :
    Indices M (price k f G E n T b d a z i v w) := by
  intro Γ A j r u m
  let g := gapD (profileD h G E n t b d (Num.const z) u (Num.const i) m (RV.const v))
    (profileD h G E n t b d (Num.const z) u (liftD G n (Num.const a) (Num.const i) m)
      (acts (Num.const a) m) (RV.const w))
  exact weightedD g g

theorem price_eq (h : Chart k f) (l : i < pow k) (e : Motion b d a v w)
    (G : M.obj) (E : Real M) (n : N M) (T : N M → Real M → N M) (z j : N M) (r : Real M) :
    price k f G E n T b d a z i v w j r =
      motionCost (Domain k f n E) (residual k) (observe k f (received G T)) (lifted k f G n)
        b d a z j (displaced b d j r v) (install (f i) r) := by
  obtain ⟨c,y⟩ := chart_install h l r
  unfold price profile motionCost lifted
  rw [c,y,e.2 r j]

theorem tally_entry {H : N M → Real M → N M} (y : Indices M H) (l : i < n) (r : Real M) :
    H i r ≤ tally H n r := by
  apply ll _ (tally_mono y (Sle.mpr l) r)
  rw [tally_s y]
  exact leQ _ _

theorem price_budget (h : Chart k f) (l : i < pow k) (e : Motion b d a v w)
    (y : Chart d g) (G : M.obj) (E : Real M) (n : N M) (t : Indices M T) (z m : N M)
    (r : Real M) :
    tally (price k f G E n T b d a z i v w) m r ≤
      motionSum (Domain k f n E) (residual k) (observe k f (received G T)) (lifted k f G n)
        b d g a z m (install (f i) r) := by
  let s := install (f i) r
  let F := price k f G E n T b d a z i v w
  let Q := motionRow (Domain k f n E) (residual k) (observe k f (received G T))
    (lifted k f G n) b d g a z
  have p : Region M (Domain k f n E) := domainD h n E
  have u : SignalD M (observe k f (received G T)) := observeD h (receivedD G t)
  have c : Indices M F := priceD h G E n t _ _ _ _ _ _ _
  have q : Indices M Q := fun j r => motionRowD p (residualD _) u (liftedD h G n)
    b y (Num.const _) (Num.const _) j r
  refine D.ind (r:=fun j => tally F j r ≤ tally Q j s) ?_ ?_ ?_ m
  · let j := Num.norm (V.root M)
    exact (tallyD c j (RV.const _)).le (tallyD q j (RV.const _))
  · rw [tally_zero c]; exact zle _
  intro j x
  rw [tally_s c,tally_s q]
  apply sum_mono x
  obtain ⟨o,t₀,B⟩ := (y.2.2 (displaced b d j r v)).mp ⟨_,rfl⟩
  unfold F
  rw [price_eq h l e,← B]
  unfold Q motionRow
  apply tally_entry _ t₀
  exact fun j r => motionCostD p (residualD k) u (liftedD h G n) b d (Num.const _)
    (Num.const _) (Num.const _) ((FnV.fixed y.1).call j) r

end Directions
end IU222FO.Decode
