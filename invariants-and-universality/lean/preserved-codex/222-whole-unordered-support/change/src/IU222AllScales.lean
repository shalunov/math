import IU222ScaleCompare
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y Z : Real M → Real M} {d b c : N M} {f : Fn M}

theorem distance_scale (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (z : SignalD M Z) (o n : N M) (h : Chart d f) (r : Real M) (l : 0 < b) (v : b ≤ c) :
    weighted (distanceSum P X Y Z o d b f n r) (square c) ≤
    plus (weighted (distanceSum P X Y Z o d c f n r) (twice (square b)))
      (weighted n (weighted (pow d) (weighted (eight M) (square c)))) := by
  apply tally_scale (F:=rowGap P X Y Z o d b f) (G:=rowGap P X Y Z o d c f)
    (fun j r => rowGapD p x y z o h (Num.const b) j r)
    (fun j r => rowGapD p x y z o h (Num.const c) j r)
  intro j _
  apply tally_scale (F:=fun i => scoreGap P X Y Z o d b j (f i))
    (G:=fun i => scoreGap P X Y Z o d c j (f i))
    (fun i r => scoreGapD p x y z o d (Num.const b) (Num.const j) ((FnV.fixed h.1).call i) r)
    (fun i r => scoreGapD p x y z o d (Num.const c) (Num.const j) ((FnV.fixed h.1).call i) r)
  exact fun i _ => score_scale p x y z o d j (f i) r l v

/-- The bound k is fixed before the internal horizon is chosen. -/
theorem all_scales (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (z : SignalD M Z) (o : N M) (h : Chart d f) (r : Real M)
    (k : N M) (a : ∀ n m, ∃ c, m ≤ c ∧
      distanceSum P X Y Z o d c f n r ≤ weighted k (square c)) :
    ∀ n, ∃ m, ∀ b, m ≤ b →
      distanceSum P X Y Z o d b f n r ≤ weighted (plus (twice k) (eight M)) (square b) := by
  intro n
  refine ⟨S (plus n (pow d)),fun b w => ?_⟩
  obtain ⟨c,v,t⟩ := a n b
  have u := Sle.mp w
  have l := llt (zle _) u
  have s : weighted n (pow d) ≤ square b :=
    rectangle (.inr (llt (leP _ _) u)) (.inr (llt (leQ _ _) u))
  apply cancel_right (wt_positive (tll l v) (tll l v))
  apply ll (distance_scale p x y z o n h r l v)
  rw [wt_left_add,wt_left_add,← wt_assoc n,← wt_assoc (weighted n _)]
  apply sum_mono
  · apply ll (wt_monoL _ t)
    rw [mul_twice,wt_swap,twice_mul,twice_mul]; exact refl _
  rw [wt_comm _ (eight M)]
  exact wt_monoL _ (wt_monoR _ s)

end IU222FO.Decode
