import IU222EnergyStep
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {F H : Real M → N M} {J : N M → Real M → N M} {b : N M}

theorem layer_plus_bound (ad : AD M) (p : Region M P)
    (u : IndexD M F) (v : IndexD M H) {a b : N M}
    (l : ∀ r, P r → F r ≤ a) (m : ∀ r, P r → H r ≤ b) :
    Under (layers (fun r => plus (F r) (H r)) (plus a b) P)
      (addCost (layers F a P) (layers H b P)) := by
  have t : IndexD M (fun r => plus (F r) (H r)) := fun r => (u r).add (v r)
  have f := layers_ad (J:=fun r => plus (F r) (H r)) ad t (plus a b)
  have h := combine_ad (layers_ad ad u a) (layers_ad ad v b)
  apply charge_partition f h p u l
  intro i d
  have q : Region M (fun r => P r ∧ F r = i) := fun r => (p r).and ((u r).eq (Num.const _))
  apply charge_partition f h q v (fun r z => m r z.1)
  intro j e
  let R := fun r => (P r ∧ F r = i) ∧ H r = j
  have w : Region M R := fun r => (q r).and ((v r).eq (Num.const _))
  apply exact_under; intro k
  unfold combine addCost
  rw [layers_constant (J:=fun r => plus (F r) (H r)) t w (sum_mono d e)
    (fun r s => by rw [s.1.2,s.2]),layers_constant u w d (fun _ s => s.1.2),
    layers_constant v w e (fun _ s => s.2)]
  rw [wt_comm (plus i j),wt_add,wt_comm _ i,wt_comm _ j]
  exact refl _

def pathEnergy (J : N M → Real M → N M) (n : N M) (r : Real M) :=
  iter 0 (fun j a => plus a (square (gap (J j r) (J (S j) r)))) n

theorem pathD (u : Indices M J) : Indices M (pathEnergy J) := by
  intro Γ A n r a v
  apply Num.iter (s:=fun t j x => plus x (square (gap (J j (r t)) (J (S j) (r t)))))
    (Num.const _) a
  let j := (Num.norm (V.last A)).up
  let g := gapD (u j v.up.up) (u j.s v.up.up)
  exact (Num.norm (V.last _)).add (weightedD g g)

theorem path_step (u : Indices M J) (r : Real M) :
    Step (fun j a => plus a (square (gap (J j r) (J (S j) r)))) :=
  fun j a =>
    let g := gapD (u j (RV.const r)) (u j.s (RV.const r))
    a.add (weightedD g g)

theorem path_zero (u : Indices M J) (r : Real M) : pathEnergy J 0 r = 0 :=
  iter_zero _ (path_step u r)

theorem path_s (u : Indices M J) (n : N M) (r : Real M) :
    pathEnergy J (S n) r =
      plus (pathEnergy J n r) (square (gap (J n r) (J (S n) r))) :=
  iter_succ _ (path_step u r) _

theorem path_bound (u : Indices M J) (l : ∀ i r, J i r ≤ b) (n : N M) (r : Real M) :
    pathEnergy J n r ≤ weighted n (square b) := by
  apply D.ind (r:=fun i => pathEnergy J i r ≤ weighted i (square b)) _ _ _ n
  · let i := Num.norm (V.root M)
    exact (pathD u i (RV.const _)).le (weightedD i (Num.const _))
  · rw [path_zero u]; exact zle _
  intro i h
  rw [path_s u,wt_s]
  have g := gap_le (l i r) (l (S i) r)
  exact sum_mono h (rectangle g g)

def energyCost (J : N M → Real M → N M) (b n : N M) :=
  layers (pathEnergy J n) (weighted n (square b))

theorem cost_s (ad : AD M) (p : Region M P) (u : Indices M J) (l : ∀ i r, J i r ≤ b)
    (n : N M) : Under (energyCost J b (S n) P)
      (addCost (energyCost J b n P) (diffCost (J n) (J (S n)) b P)) := by
  let G := fun r => square (gap (J n r) (J (S n) r))
  have v : IndexD M G := fun r =>
    let g := gapD (u (Num.const _) r) (u (Num.const _) r)
    weightedD g g
  have e : pathEnergy J (S n) = (fun r => plus (pathEnergy J n r) (G r)) :=
    funext (path_s u n)
  rw [energyCost,e,wt_s]
  apply layer_plus_bound ad p (fun r => pathD u (Num.const _) r) v
    (fun r _ => path_bound u l n r)
  intro r _
  have d := gap_le (l n r) (l (S n) r)
  exact rectangle d d

end IU222FO.Decode
