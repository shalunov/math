import IU222ProductCharge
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

theorem layers_floor {J : N M → Real M → N M} (v : Indices M J)
    {q m l e : N M} (h : m ≤ l) (k : ∀ i, i < m → q ≤ plus (J i r) e) :
    weighted q m ≤ plus (tally J l r) (weighted e l) := by
  apply ll _ (sum_mono (tally_mono v h r) (wt_monoR e h))
  refine D.ind (r:=fun j => j ≤ m → weighted q j ≤ plus (tally J j r) (weighted e j))
    ?_ ?_ ?_ m (refl _)
  · let j := Num.norm (V.root M)
    exact (j.le (Num.const _)).imp ((weightedD (Num.const _) j).le
      ((tallyD v j (RV.const _)).add (weightedD (Num.const _) j)))
  · intro _; rw [weighted_zero]; exact zle _
  intro j u s
  rw [weighted_s,weighted_s,tally_s v,add_swap]
  exact sum_mono (u (ll (.inr (next _)) s)) (k _ (Sle.mp s))

def childRank (P : Real M → Prop) (X Y : Real M → Real M) (T : N M → Real M → Prop)
    (i o d b j u : N M) (r : Real M) :=
  cutIndex (Reading P X Y T i (Cyl (candidate (X r) o d j u) (baseAt o d (S j))) r) b

theorem child_realized {o u : N M} {s : Real M} (l : Level d u)
    (h : History P X (Cyl (X r) (baseAt o d j)) s)
    (e : Y s = Y r) (g : digitTest X (digitQuery o d j u) s) :
    stepSquare (digitRanks P X Y T i b o d) j s =
      square (gap (digitRanks P X Y T i b o d j r) (childRank P X Y T i o d b j u r)) := by
  have a := rev (agreeCyl h.2)
  have v := candidate_head (X r) o d j u
  have t : Agree (X s) (candidate (X r) o d j u) (baseAt o d j) :=
    fun k y => (a k y).trans (v k y).symm
  simp only [digitTest,digitQuery,lo_cp,hi_cp,Digit] at g
  have z := (digit_eq t).mp (g.trans (candidate_digit _ _ _ l).symm)
  unfold stepSquare digitRanks
  rw [rank_fixed e a]
  simp only [childRank,cutIndex,Reading,Prob,rankAt,Predicts,cyl_eq z,e]

theorem slot_charge (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) (h : FibreOrder P X Y (digitTest X) (allJumps P X Y T) r)
    (g : P r) (i o b j : N M) {u : N M} (l : Level d u) :
    weighted (digitScore P X Y o d b j u r)
      (square (gap (digitRanks P X Y T i b o d j r) (childRank P X Y T i o d b j u r))) ≤
    plus (predictable P X Y (stepSquare (digitRanks P X Y T i b o d)) o d b (square b) j r)
      (weighted (S 1) (square b)) := by
  have v : Indices M (stepSquare (digitRanks P X Y T i b o d)) := stepSquareD (digitRanksD p x y t i b o d)
  have f : Indices M (layerForecast P X Y (stepSquare (digitRanks P X Y T i b o d)) o d b j) :=
    fun z r => lowerRankD p x y (tailD v) ((Num.const _).cp z) (Num.const _) (Num.const _) r
  apply layers_floor f
  · have m := gap_le (rank_spec p x y t i b (baseAt o d j) r).2
      (reading_grid p x y t i (Cyl (candidate (X r) o d j u) (baseAt o d (S j))) b r).2
    exact rectangle m m
  intro m k
  rw [uniform_jump]
  apply fibre_rank p x y (digitTests x) (allJumpsD p x y t) h g
  intro s a e z
  simp only [allJumps,JumpTest,lo_cp,hi_cp]
  rw [child_realized l a e z]
  exact k

end IU222FO.Decode
