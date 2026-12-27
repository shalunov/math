import IU222RowCharge
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y Z W : Real M → Real M}
    {T U : N M → Real M → Prop} {i j w a b c d : N M} {r : Real M}

theorem sum_after {F G : N M → Real M → N M} (u : Indices M F) (v : Indices M G)
    (n m : N M) (r : Real M) (e : ∀ j, m ≤ j → weighted (F j r) a ≤ plus (weighted (G j r) b) c)
    (l : weighted (tally F m r) a ≤ d) :
    weighted (tally F n r) a ≤ plus d (plus (weighted (tally G n r) b) (weighted n c)) := by
  rcases total n m with h|h
  · exact ll (ll (wt_monoL _ (tally_mono u h r)) l) (leP _ _)
  obtain ⟨t,rfl⟩ := IU821FO.apart (.inr h)
  apply D.ind (r:=fun i => weighted (tally F (plus m i) r) a ≤
    plus d (plus (weighted (tally G (plus m i) r) b) (weighted (plus m i) c))) _ _ _ t
  · let j := (Num.const m).add (Num.norm (V.root M))
    exact (weightedD (tallyD u j (RV.const _)) (Num.const _)).le
      ((Num.const _).add ((weightedD (tallyD v j (RV.const _)) (Num.const _)).add
        (weightedD j (Num.const _))))
  · rw [p0]; exact ll l (leP _ _)
  intro i k
  rw [ps,tally_s u,tally_s v,wt_left_add,wt_left_add,wt_s,
    add_swap (weighted (tally G _ r) b),← add_assoc d]
  exact sum_mono k (e _ (leP _ _))

theorem row_bound (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (w : SignalD M W) (o b j : N M) (r : Real M) {f : Fn M} (a : Chart d f) :
    rowGap P X Y W o d b f j r ≤ weighted (pow d) (square b) := by
  apply tally_bound (J:=fun i => scoreGap P X Y W o d b j (f i))
    (fun i r => scoreGapD p x y w o d (Num.const b) (Num.const j) ((FnV.fixed a.1).call i) r)
  intro i s
  have l := gap_le (rank_spec p x y (digitTests x) (digitQuery o d j (f i)) b
    (baseAt o d j) s).2 (rank_spec p x w (digitTests x) (digitQuery o d j (f i)) b
    (baseAt o d j) s).2
  exact rectangle l l

def horizonCost (d m k : N M) := plus (weighted m (pow d))
  (plus (weighted k (weighted (pow d) (eight M))) (weighted (pow d) (loss M)))

theorem coarse_sum {n k m D J : N M} (v : 0 < b) (l : n ≤ b)
    (h : weighted D b ≤ plus (weighted (weighted m (pow d)) (cubeScale b))
      (plus (weighted J (weighted (pow d) (eight M)))
        (weighted n (weighted (weighted (pow d) (loss M)) (square b)))))
    (t : J < weighted (cubeScale b) k) :
    D ≤ weighted (horizonCost d m k) (square b) := by
  apply cancel_right v
  apply ll h
  rw [wt_assoc (horizonCost d m k),wt_comm (square b) b]
  change _ ≤ weighted _ (cubeScale b)
  rw [horizonCost,wt_left_add,wt_left_add]
  apply monoR
  apply sum_mono
  · apply ll (wt_monoL _ (.inr t))
    rw [wt_assoc (cubeScale b),wt_comm (cubeScale b)]
    exact refl _
  rw [cubeScale,← wt_assoc n,wt_comm n,wt_assoc (weighted (pow d) (loss M))]
  exact wt_monoR _ (wt_monoL _ l)

end IU222FO.Decode
