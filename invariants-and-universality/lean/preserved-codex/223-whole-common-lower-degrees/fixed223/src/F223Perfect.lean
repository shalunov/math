import F223Prune
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding

variable {o p q u v' : Fn M} {B L R Q a₀ c v₀ h N₀ l s t₀ : N M}
variable {T U : N M}
variable {D₀ : N M → N M → Real M → N M → N M} {τ : N M → Real M → N M}
  {σ : N M → Real M → Real M} {r₀ r₁ b₀ : Real M}
variable {P R : Real M → Prop}

def crowdedFiber (P : Real M → Prop) :=
  ∀ w : N M, (∃ r, P r ∧ InCyl r w) → ∀ z : Real M, ∃ s, P s ∧ InCyl s w ∧ s ≠ z

def sameRoot (G : M.obj) (P : Real M → Prop) (x r : Real M) := P r ∧ Root G r = Root G x

theorem crowded_ae (ad : AD M) (o : Obstruction x 1 G C₀ E₀) (d : Region M P)
    (v : envelopes G P H) :
    AE M (fun r => P r → pruned G P H r ∧
      crowdedFiber (sameRoot G (pruned G P H) r)) := by
  let Q := pruned G P H
  have q : Region M Q := prunedD G H d
  let B := fun w r => Q r ∧ InCyl r w
  let T := fun w r => B w r ∧ ¬ Escape G x (B w) r
  have t : ChoiceDef M T := by
    intro Γ A i r a e
    apply ((q e).and (inCylD e a)).and
    apply D.neg; apply D.exR
    let s := RV.view (V.last A)
    exact ((q s).and (inCylD s a.up)).and ((sameD (rootD G e.up) (rootD G s)).and
      (D.TLe e.up ((RV.const x).join s)).neg)
  have u (w) : AE M (fun r => ¬ T w r) := by
    have h : Region M (B w) := fun r => (q r).and (inCylD r (Num.const _))
    apply (escape_ae ad o (prediction_impossible ad o) x h).imp
    exact fun _ e b => b.2 (e b.1)
  let R := fun r => Q r ∧ ¬∃ w, T w r
  have e : Region M R := by
    intro Γ A r a
    apply (q a).and; apply D.neg; apply D.exN
    exact t (Num.norm (V.last _)) a.up
  have a := pruned_full ad d v
  have g : AE M (fun r => P r → R r) :=
    (a.both (all_indices ad t u)).imp (fun _ h p => ⟨h.1 p,h.2⟩)
  apply (a.both (all_cells ad d v e g)).imp
  rintro r ⟨l,k⟩ p
  refine ⟨l p,?_⟩
  rintro w ⟨j,⟨m,y⟩,z⟩ s
  obtain ⟨b,⟨c,h⟩,i,f⟩ := k w ⟨j,m,z,y⟩
  by_cases eq : b = s
  · have a : Escape G x (B w) b := byContradiction fun no => h ⟨w,⟨c,i⟩,no⟩
    obtain ⟨t,⟨q',u'⟩,v',p'⟩ := a
    exact ⟨t,⟨q',v'.symm.trans f⟩,u',fun y => p' (by rw [y,←eq]; exact join_r _ _)⟩
  exact ⟨b,⟨c,f⟩,i,eq⟩

def Avoid (P : Real M → Prop) (B : M.obj) (i w v : N M) :=
  lo w < lo v ∧ (∀ s, InCyl s v → InCyl s w) ∧
    (∃ s, P s ∧ InCyl s v) ∧ ¬InCyl (IU222FO.row M B i.v) v

theorem avoidD {i j k : Γ → N M} (d : Region M P) (B : M.obj) (a : Num A i) (w : Num A j)
    (v : Num A k) : D A (fun t => Avoid P B (i t) (j t) (k t)) := by
  let r := RV.view (V.last A)
  exact (w.lo.lt v.lo).and ((allR ((inCylD r v.up).imp (inCylD r w.up))).and
    ((D.exR ((d r).and (inCylD r v.up))).and
      (inCylD (RV.view ((V.const B).rd a.v)) v).neg))

theorem avoid_exists {B : M.obj} (p : crowdedFiber P) (h : ∃ r, P r ∧ InCyl r w) (i : N M) :
    ∃ v, Avoid P B i w v := by
  obtain ⟨s,u,t,e⟩ := p w h (IU222FO.row M B i.v)
  obtain ⟨j,z⟩ := not_forall.mp (mt Real.by_bit e)
  let l := S (plus (lo w) j)
  have k : lo w < l := ltS.mpr (leP _ _)
  refine ⟨Cyl s l,by rw [Cyl,lo_tab]; exact k,
    fun _ b => t.transfer ((agreeCyl b).mono (.inr k)),⟨s,u,own s l⟩,?_⟩
  exact fun v => z (agreeCyl v _ (ltS.mpr (leQ _ _)))

end IU223FO.Fixed
