import IU222SquarePath
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {J : N M → Real M → N M} {b : N M}

theorem indexedLayersD (p : Region M P) (u : Indices M J)
    {n i k : Γ → N M} (a : Num A n) (g : Num A i) (z : Num A k) :
    Num A (fun t => layers (J (i t)) (n t) P (k t)) := by
  apply Num.iter (s:=fun t m v => plus v (units (fun r => P r ∧ m < J (i t) r) (k t)))
    (Num.const _) a
  let j := (Num.norm (V.last A)).up
  let r := RV.view (V.last A.up.up.up.up)
  exact (Num.norm (V.last A.up)).add
    (unitsD (P:=fun s r => P r ∧ asN M s.1.2 < J (i s.1.1) r) z.up.up
      ((p r).and (j.up.up.up.lt (u g.up.up.up.up.up r))))

def ceilingCost (P : Real M → Prop) (b n : N M) :=
  timesCost (plus (square b) (weighted n (plus b b))) (units P)

def EnergyBound (P : Real M → Prop) (J : N M → Real M → N M) (b n : N M) :=
  Under (addCost (energyCost J b n P) (squareCost (J 0) b P))
    (addCost (squareCost (J n) b P) (timesCost (weighted n (plus b b)) (units P)))

theorem energyBoundD (p : Region M P) (u : Indices M J) (b : N M) :
    D (base M) (fun t => EnergyBound P J b (asN M t)) := by
  let n := (Num.norm (V.root M)).up.up
  let c := (Num.norm (V.last (base M))).up
  let k := Num.norm (V.last (base M).up)
  have f : Indices M (fun i r => square (J i r)) := fun i r => weightedD (u i r) (u i r)
  let z := Num.const (A:=(base M).up.up) (square b)
  let e := indexedLayersD p (pathD u) (weightedD n z) n k
  let v := indexedLayersD (J:=fun i r => square (J i r)) p f z n k
  let t := indexedLayersD (J:=fun i r => square (J i r)) p f z (Num.const 0) k
  let d := weightedD (weightedD n (Num.const (plus b b)))
    (unitsD (P:=fun _ => P) k (p (RV.view (V.last _))))
  exact D.exN (D.allN ((e.add t).le ((v.add d).add c)))

theorem energy_zero (p : Region M P) (u : Indices M J) (b : N M) : EnergyBound P J b 0 := by
  apply exact_under
  intro k
  have e : IndexD M (pathEnergy J 0) := fun r => pathD u (Num.const _) r
  unfold addCost energyCost timesCost
  rw [wt_zero,layer_zero e p,wt_zero,wt_zero,zp,p0]
  exact refl _

theorem cascade {A B C D E F G H : Fn M} (u : Under A (addCost B C))
    (v : Under (addCost B D) (addCost E F)) (w : Under (addCost C E) (addCost G H)) :
    Under (addCost A D) (addCost G (addCost F H)) := by
  apply Under.trans (u.add (under_refl D))
  apply Under.trans (T:=addCost C (addCost B D))
  · apply exact_under; intro k
    unfold addCost; rw [IU823FO.comm (B k) (C k),add_assoc]
    exact refl _
  apply Under.trans ((under_refl C).add v)
  apply Under.trans (T:=addCost (addCost C E) F)
  · exact exact_under (fun _ => .inl (add_assoc _ _ _).symm)
  apply Under.trans (w.add (under_refl _))
  apply exact_under; intro k
  unfold addCost; rw [add_assoc,IU823FO.comm (H k)]; exact refl _

theorem energy_bound (ad : AD M) (p : Region M P) (u : Indices M J) (l : ∀ i r, J i r ≤ b)
    (step : ∀ n, Under (addCost (diffCost (J n) (J (S n)) b P) (squareCost (J n) b P))
      (addCost (squareCost (J (S n)) b P) (rankLoss P b))) (m : N M) :
    EnergyBound P J b m := by
  apply D.ind (r:=EnergyBound P J b) (energyBoundD p u b) (energy_zero p u b) _ m
  intro n h
  apply Under.trans (cascade (cost_s ad p u l n) h (step n))
  apply Under.add (under_refl _)
  apply exact_under; intro k
  unfold addCost rankLoss timesCost
  rw [wt_s,wt_comm (plus (weighted n _) _),wt_add (units P k)]
  rw [wt_comm (units P k) (weighted n _),wt_comm (units P k) (plus b b)]
  exact refl _

theorem energy_ceiling (ad : AD M) (p : Region M P) (u : Indices M J) (l : ∀ i r, J i r ≤ b)
    {m : N M} (h : EnergyBound P J b m) :
    Under (energyCost J b m P) (ceilingCost P b m) := by
  apply Under.trans (exact_under (fun k => leP _ (squareCost (J 0) b P k)))
  apply Under.trans h
  apply Under.trans ((square_bounded ad p (fun r => u (Num.const m) r)
    (fun r _ => l m r)).add (under_refl _))
  apply exact_under; intro k
  unfold addCost ceilingCost timesCost
  rw [wt_comm (plus _ _),wt_add (units P k),wt_comm (units P k) (square b),
     wt_comm (units P k) (weighted _ _)]
  exact refl _

end IU222FO.Decode
