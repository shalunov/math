import IU222TallyBound
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y : Real M → Real M} {J : N M → Real M → N M}
    {b : N M}

theorem layer_plus_rev (ad : AD M) (p : Region M P) {F H : Real M → N M}
    (u : IndexD M F) (v : IndexD M H) {a b : N M}
    (l : ∀ r, P r → F r ≤ a) (m : ∀ r, P r → H r ≤ b) :
    Under (addCost (layers F a P) (layers H b P))
      (layers (fun r => plus (F r) (H r)) (plus a b) P) := by
  have t : IndexD M (fun r => plus (F r) (H r)) := fun r => (u r).add (v r)
  have f := layers_ad (J:=fun r => plus (F r) (H r)) ad t (plus a b)
  have h := combine_ad (layers_ad ad u a) (layers_ad ad v b)
  apply charge_partition h f p u l
  intro i d
  have q : Region M (fun r => P r ∧ F r = i) := fun r => (p r).and ((u r).eq (Num.const _))
  apply charge_partition h f q v (fun r z => m r z.1)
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

def predictable (P : Real M → Prop) (X Y : Real M → Real M)
    (J : N M → Real M → N M) (o d a b n : N M) :=
  tally (layerForecast P X Y J o d a n) b

theorem predictableD (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (u : Indices M J) (o d a b : N M) : Indices M (predictable P X Y J o d a b) := by
  intro Γ A n r w v
  apply Num.iter (s:=fun t i m => plus m (layerForecast P X Y J o d a (n t) i (r t)))
    (Num.const _) (Num.const _)
  let i := (Num.norm (V.last A)).up
  exact (Num.norm (V.last A.up)).add (lowerRankD (T:=fun z r => hi z < J (lo z) r)
    p x y (tailD u) (w.up.up.cp i) (Num.const _)
    (baseD (Num.const _) (Num.const _) w.up.up) v.up.up)

theorem predictable_le (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (u : Indices M J) (o d a b n : N M) (r : Real M) :
    predictable P X Y J o d a b n r ≤ weighted b a := by
  have g : Indices M (layerForecast P X Y J o d a n) := fun i r =>
    lowerRankD p x y (tailD u) ((Num.const _).cp i) (Num.const _) (Num.const _) r
  exact tally_bound g (fun i r => ll (pred_below _)
    (rank_spec (T:=fun z r => hi z < J (lo z) r) p x y (tailD u)
      (cp n i) a (baseAt o d n) r).2) _ _

theorem conditional_cost (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (u : Indices M J) (l : ∀ j r, J j r ≤ b) (o d a m : N M) :
    Under (layers (tally (predictable P X Y J o d a b) m) (weighted m (weighted b a)) P)
      (timesCost a (layers (tally J m) (weighted m b) P)) := by
  let F := fun n => layers (tally J n) (weighted n b) P
  have f : Tabulated M F :=
    fun i k => indexedLayersD p (tallyD u) (weightedD i (Num.const _)) i k
  apply tally_under ad p (predictableD p x y u o d a b)
    (predictable_le p x y u o d a b) (G:=fun j => layers (J j) b P) f a
    (fun i => forecast_charge ad p x y u o d a i b)
  intro i
  unfold F
  rw [wt_s,show tally J (S i) = (fun r => plus (tally J i r) (J i r)) from funext (tally_s u i)]
  exact layer_plus_rev ad p (fun r => tallyD u (Num.const _) r) (fun r => u (Num.const _) r)
    (fun r _ => tally_bound u l i r) (fun r _ => l i r)

end IU222FO.Decode
