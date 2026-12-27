import IU222ChordEstimate
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Switch
set_option maxHeartbeats 8000000
variable {T L : N M → Real M → N M} {f g : Fn M} {k n b d i j p q a : N M}
    {G : M.obj} {x C E r s u v w : Real M} {P Q : Real M → Prop}
    {Y F : Real M → Real M}


open IU863.Labels.Walsh Lean.Grind.OrderedRing
set_option maxHeartbeats 12000000
variable {m c h : N M} {A₀ B₀ : Real M → Z M}


def spoke (k n : N M) (f : Fn M) (r : Real M) (i : N M) :=
  pos (if bit r i = 1 then yAxis k n (f i) else xAxis k n (f i))
def wave (k n : N M) (f : Fn M) (i : N M) (r : Real M) :=
  num (prodN (spoke k n f r) i)
def dot (m : N M) (F H : Real M → Z M) := mass m (fun r => F r * H r)

theorem spokeD (k n : N M) {f : Γ → Fn M} {r : Γ → Real M} (v : FnV A f) (u : RV A r) :
    FnV A (fun t => spoke k n (f t) (r t)) := by
  let i := Num.norm (V.last A)
  have a := v.up.call i
  exact (ZV.cond ((bitD u.up i).eq (Num.const _)) (yAxisD k n a) (xAxisD k n a)).posN

theorem spokeI (k n : N M) (v : Inside f) (r : Real M) : Inside (spoke k n f r) :=
  graph_exists ((spokeD k n (FnV.fixed v) (RV.const r)).call (Num.norm (V.root _)))

theorem waveD (k n : N M) {f : Γ → Fn M} {i : Γ → N M} {r : Γ → Real M}
    (v : FnV A f) (w : Num A i) (u : RV A r) :
    ZV A (fun t => wave k n (f t) (i t) (r t)) :=
  ZV.nat (prodD (spokeD k n v u) w)

theorem waveR (k n i : N M) (v : Inside f) : ZR (wave k n f i) :=
  fun _ _ _ u => waveD _ _ (FnV.fixed v) (Num.const _) u

theorem wave0 (k n : N M) (v : Inside f) (r : Real M) : wave k n f 0 r = 1 := by
  rw [wave,prod0 (spokeI _ _ v r),n1]

theorem waveS (v : Inside f) (w : f i ≤ k) (n : N M) (r : Real M) :
    wave k n f (S i) r = wave k n f i r *
      (if bit r i = 1 then yAxis k n (f i) else xAxis k n (f i)) := by
  rw [wave,prodS (spokeI _ _ v r),nweight,spoke,pos_value]
  apply congrArg (fun a => wave k n f i r * a)
  apply ite_eq_left
  split
  · exact y_pos _ _ _
  exact x_pos _ w

theorem wave_flat (k n : N M) (v : Inside f) (i : N M) : Flat i (wave k n f i) := by
  intro r s u
  have t : ∀ j, j ≤ i → wave k n f j r = wave k n f j s := by
    refine fun j => D.ind (r:=fun j => j ≤ i → wave k n f j r = wave k n f j s) ?_ ?_ ?_ j
    · let j := Num.norm (V.root M)
      exact (j.le (Num.const i)).imp ((waveD k n (FnV.fixed v) j (RV.const r)).eq
        (waveD k n (FnV.fixed v) j (RV.const s)))
    · intro _; rw [wave0 k n v,wave0 k n v]
    intro j h l
    have a := h (ll (.inr (next j)) l)
    unfold wave at *
    rw [prodS (spokeI _ _ v r),prodS (spokeI _ _ v s),nweight,nweight,a,spoke,spoke,
      u _ (tll (next j) l)]
  exact t i (refl _)

end Switch
end IU222FO.Decode
