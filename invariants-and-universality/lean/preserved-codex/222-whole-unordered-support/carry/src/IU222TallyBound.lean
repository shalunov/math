import IU222ConditionalCharge
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y : Real M → Real M} {J : N M → Real M → N M} {b : N M}

def Tabulated (M : Model.{u}) (F : N M → Fn M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i k : Γ → N M},
    Num A i → Num A k → Num A (fun r => F (i r) (k r))

theorem tally_under (ad : AD M) (p : Region M P) (u : Indices M J) (h : ∀ i r, J i r ≤ b)
    {F G : N M → Fn M} (d : Tabulated M F) (a : N M)
    (l : ∀ i, Under (layers (J i) b P) (timesCost a (G i)))
    (w : ∀ i, Under (addCost (F i) (G i)) (F (S i))) (n : N M) :
    Under (layers (tally J n) (weighted n b) P) (timesCost a (F n)) := by
  apply D.ind (r:=fun i => Under (layers (tally J i) (weighted i b) P) (timesCost a (F i))) _ _ _ n
  · let i := (Num.norm (V.root M)).up.up
    let c := (Num.norm (V.last (base M))).up
    let k := Num.norm (V.last (base M).up)
    exact D.exN (D.allN ((indexedLayersD p (tallyD u) (weightedD i (Num.const _)) i k).le
      ((weightedD (Num.const _) (d i k)).add c)))
  · have j : IndexD M (tally J 0) := fun r => tallyD u (Num.const _) r
    exact exact_under fun k => by rw [wt_zero,layer_zero j p]; exact zle _
  intro i ih
  rw [wt_s,show tally J (S i) = (fun r => plus (tally J i r) (J i r)) from funext (tally_s u i)]
  apply Under.trans (layer_plus_bound ad p (fun r => tallyD u (Num.const _) r)
    (fun r => u (Num.const _) r) (fun r _ => tally_bound u h i r) (fun r _ => h i r))
  apply Under.trans (ih.add (l i))
  apply Under.trans _ ((w i).scale a)
  exact exact_under fun _ => .inl (wt_add _ _ _).symm

def layerForecast (P : Real M → Prop) (X Y : Real M → Real M)
    (J : N M → Real M → N M) (o d a n i : N M) :=
  lowerRank P X Y (fun z r => hi z < J (lo z) r) (cp n i) a (baseAt o d n)

theorem tailD (u : Indices M J) : ChoiceDef M (fun z r => hi z < J (lo z) r) :=
  fun z r => z.hi.lt (u z.lo r)

theorem forecast_charge (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (u : Indices M J) (o d a n m : N M) :
    Under (layers (tally (layerForecast P X Y J o d a n) m) (weighted m a) P)
      (timesCost a (layers (J n) m P)) := by
  have g : Indices M (layerForecast P X Y J o d a n) := fun i r =>
    lowerRankD p x y (tailD u) ((Num.const _).cp i) (Num.const _) (Num.const _) r
  have v : IndexD M (J n) := fun r => u (Num.const _) r
  have z : Tabulated M (fun i => layers (J n) i P) :=
    fun i k => layersD v (P:=fun _ => P) i k (p (RV.view (V.last _)))
  apply tally_under ad p g (fun i r => ll (pred_below _)
    (rank_spec (T:=fun z r => hi z < J (lo z) r) p x y (tailD u) (cp n i) a (baseAt o d n) r).2)
    (G:=fun i => units (fun r => P r ∧ i < J n r)) z a
  · intro i
    have h := lower_charge (T:=fun z r => hi z < J (lo z) r) ad p x y (tailD u) (cp n i) a (baseAt o d n)
    simpa only [lo_cp,hi_cp,testCost,layerForecast] using h
  intro i
  exact exact_under fun k => .inl (layer_s v p i k).symm

end IU222FO.Decode
