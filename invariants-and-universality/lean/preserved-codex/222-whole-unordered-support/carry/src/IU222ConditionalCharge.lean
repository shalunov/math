import IU222SquareTail
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y : Real M → Real M} {T : N M → Real M → Prop}
  {J : N M → Real M → N M} {b : N M}

def lowerRank (P : Real M → Prop) (X Y : Real M → Real M) (T : N M → Real M → Prop)
    (i b j : N M) (r : Real M) := pred (rankAt P X Y T i b j r)

theorem lowerRankD (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (t : ChoiceDef M T)
    {i b j : Γ → N M} {r : Γ → Real M}
    (u : Num A i) (v : Num A b) (w : Num A j) (a : RV A r) :
    Num A (fun z => lowerRank P X Y T (i z) (b z) (j z) (r z)) :=
  (minD (P:=fun z a => ¬Predicts P X Y T (i z) a (b z) (j z) (r z))
    (predictsD p x y t u.up (Num.norm (V.last _)) v.up w.up a.up).neg).pred

theorem pred_below (a : N M) : pred a ≤ a := by
  rcases casesN a with rfl|⟨j,rfl⟩
  · rw [pred0]; exact refl _
  rw [pred_s]; exact .inr (next _)

theorem lower_charge (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) (i b j : N M) :
    Under (layers (lowerRank P X Y T i b j) b P) (timesCost b (testCost (T i) P)) := by
  let R := rankAt P X Y T i b j
  have u : IndexD M R := fun r => rankD p x y t i b (Num.const _) r
  have v : IndexD M (lowerRank P X Y T i b j) := fun r => (u r).pred
  have l : Region M (T i) := fun r => t (Num.const _) r
  apply charge_partition (layers_ad ad v b) (multiply_ad (test_ad ad l) b) p u
    (fun r _ => (rank_spec p x y t i b j r).2)
  intro a c
  let Q := fun r => P r ∧ R r = a
  have q : Region M Q := fun r => (p r).and ((u r).eq (Num.const _))
  have d : AtDepth P X Y j Q := ⟨fun _ => And.left,fun r s g o w l =>
    and_congr (iff_of_true g o) (by unfold R; rw [rank_fixed w l])⟩
  apply Under.trans (T:=timesCost (pred a) (units Q))
  · exact exact_under fun k => .inl (layers_constant v q (ll (pred_below _) c)
      (fun r e => congrArg pred e.2) k)
  rcases casesN a with rfl|⟨a,rfl⟩
  · exact exact_under fun k => by rw [timesCost,pred0,wt_zero]; exact zle _
  rw [pred_s]
  apply mass_under
  apply depth_lower ad p x y t q d
  intro r e
  exact not_not.mp ((rank_spec p x y t i b j r).1.2 a (by
    have w : rankAt P X Y T i b j r = S a := e.2; rw [w]; exact next _))

def tally (J : N M → Real M → N M) (n : N M) (r : Real M) :=
  iter 0 (fun i z => plus z (J i r)) n

theorem tallyD (u : Indices M J) : Indices M (tally J) := by
  intro Γ A n r a v
  exact Num.iter (s:=fun t i z => plus z (J i (r t))) (Num.const _) a
    ((Num.norm (V.last _)).add (u (Num.norm (V.last A)).up v.up.up))

theorem tally_s (u : Indices M J) (n : N M) (r : Real M) :
    tally J (S n) r = plus (tally J n r) (J n r) :=
  iter_succ _ (fun i a => a.add (u i (RV.const _))) _

theorem tally_zero (u : Indices M J) (r : Real M) : tally J 0 r = 0 :=
  iter_zero _ (fun i a => a.add (u i (RV.const _)))

theorem tally_bound (u : Indices M J) (h : ∀ i r, J i r ≤ b) (n : N M) (r : Real M) :
    tally J n r ≤ weighted n b := by
  apply D.ind (r:=fun i => tally J i r ≤ weighted i b) _ _ _ n
  · let i := Num.norm (V.root M)
    exact (tallyD u i (RV.const _)).le (weightedD i (Num.const _))
  · rw [tally_zero u]; exact zle _
  intro i ih
  rw [tally_s u,wt_s]; exact sum_mono ih (h i r)

end IU222FO.Decode
