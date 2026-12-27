import IU222LayerCost
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {J : Real M → N M} {P Q R : Real M → Prop} {n : N M}

theorem layersSplitD (j : IndexD M J) (p : Region M P) (q : Region M Q) (r : Region M R) :
    D (base M) (fun t => SameCost (layers J (asN M t) R)
      (addCost (layers J (asN M t) P) (layers J (asN M t) Q))) := by
  let i := (Num.norm (V.root M)).up.up
  let a := (Num.norm (V.last (base M))).up
  let k := Num.norm (V.last (base M).up)
  let x := layersD j (P:=fun _ => P) i k (p (RV.view (V.last _)))
  let y := layersD j (P:=fun _ => Q) i k (q (RV.view (V.last _)))
  let z := layersD j (P:=fun _ => R) i k (r (RV.view (V.last _)))
  exact (D.exN (D.allN (z.le ((x.add y).add a)))).and
    (D.exN (D.allN ((x.add y).le (z.add a))))

theorem layers_ad (ad : AD M) (j : IndexD M J) (n : N M) : Additive M (layers J n) where
  code := fun {_Γ _A P _k} u d => layersD j (P:=P) (Num.const _) u d
  empty := by
    intro k
    let L := fun _ : Real M => False
    have l : Region M L :=
      fun r => ((r.v.eq r.v).neg).congr (fun _ => iff_of_false (fun v => v rfl) id)
    apply D.ind (r:=fun m => layers J m L k = 0) _ (layer_zero j l _) _ n
    · exact (layersD j (P:=fun _ => L) (Num.norm (V.root _)) (Num.const _)
        (l (RV.view (V.last _)))).eq (Num.const _)
    intro m h
    rw [layer_s j l,h,zp]
    exact (test_ad ad (T:=fun r => m < J r) (fun r => (Num.const _).lt (j r))).empty _
  split := by
    intro P Q R p q r d e
    apply D.ind (r:=fun m => SameCost (layers J m R)
      (addCost (layers J m P) (layers J m Q))) (layersSplitD j p q r) _ _ n
    · apply exact_cost; intro k
      rw [addCost,layer_zero j p,layer_zero j q,layer_zero j r,p0]
    intro i h
    have g := (test_ad ad (T:=fun r => i < J r) (fun r => (Num.const _).lt (j r))).split p q r d e
    apply SameCost.trans _ ((h.add g).trans _)
    · exact exact_cost (layer_s j r i)
    apply exact_cost; intro k
    unfold addCost; rw [layer_s j p,layer_s j q,add_swap]
    rfl

theorem layers_constant (j : IndexD M J) (p : Region M P)
    {a : N M} (l : a ≤ n) (e : ∀ r, P r → J r = a) (k : N M) :
    layers J n P k = weighted a (units P k) := by
  have h (m : N M) : m ≤ a → layers J m P k = weighted m (units P k) := by
    apply D.ind (r:=fun i => i ≤ a → layers J i P k = weighted i (units P k)) _ _ _ m
    · let i := Num.norm (V.root M)
      exact (i.le (Num.const _)).imp ((layersD j (P:=fun _ => P) i (Num.const _)
        (p (RV.view (V.last _)))).eq (weightedD i (Num.const _)))
    · intro _; rw [layer_zero j p,wt_zero]
    intro i ih v
    have g : (fun r => P r ∧ i < J r) = P := funext fun r => propext
      ⟨And.left,fun u => ⟨u,by rw [e _ u]; exact Sle.mp v⟩⟩
    rw [layer_s j p,ih (ll (.inr (next _)) v),g,wt_s]
  obtain ⟨m,rfl⟩ := IU821FO.apart l
  apply D.ind (r:=fun i => layers J (plus a i) P k = weighted a (units P k)) _ _ _ m
  · exact (layersD j (P:=fun _ => P) ((Num.const _).add (Num.norm (V.root _))) (Num.const _)
      (p (RV.view (V.last _)))).eq (Num.const _)
  · rw [p0]; exact h a (refl _)
  intro i ih
  have g : Region M (fun r => P r ∧ plus a i < J r) :=
    fun r => (p r).and ((Num.const _).lt (j r))
  have t := (units_null (P:=fun r => P r ∧ plus a i < J r) g).mp (vacuous_null fun r u =>
    nlt (leP a i) (by have z := u.2; rwa [e _ u.1] at z))
  rw [ps,layer_s j p,ih,t,p0]

end IU222FO.Decode
