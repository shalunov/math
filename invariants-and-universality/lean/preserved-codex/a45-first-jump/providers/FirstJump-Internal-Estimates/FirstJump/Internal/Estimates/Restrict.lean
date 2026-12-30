import FirstJump.Internal.Estimates.Permute
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open RR.Internal RR.Internal.Listing RR.Internal.Reading
variable {f : Fn M} {P : N M → Prop} {U : Real M → Prop}
  {i j k l b n : N M} {I J : Γ → N M}


theorem partial_perm (a : Inside f) (d : LocalPred M P)
    (w : ∀ i j, P i → P j → f i = f j → i = j) (n : N M) :
    ∃ g : Fn M, Inside g ∧ (∀ i, P i → g i = f i) ∧
      ∀ i j, i < n → j < n → g i = g j → i = j := by
  obtain ⟨m,t⟩ := finite_bound a n
  let g := fun i => if P i then f i else plus (S m) i
  let i := Num.norm (V.root M)
  refine ⟨g,graph_exists (Num.cond (d i) ((FnV.fixed a).call i)
    ((Num.const _).add i)),fun i p => ite_eq_left p,?_⟩
  intro i j l s e
  unfold g at e
  by_cases h : P i <;> by_cases r : P j
  · rw [ite_eq_left h,ite_eq_left r] at e
    exact w i j h r e
  · rw [ite_eq_left h,ite_eq_right r] at e
    exact (nlt (t i l) (e.symm ▸ tll (next m) (leP _ _))).elim
  · rw [ite_eq_right h,ite_eq_left r] at e
    exact (nlt (t j s) (e ▸ tll (next m) (leP _ _))).elim
  rw [ite_eq_right h,ite_eq_right r] at e
  exact cancel e

def follows (P : N M → Prop) (f : Fn M) (y z : Real M) (n : N M) :=
  ∀ i, i < n → P i → bit z i = bit y (f i)

theorem followsD {Y Z : Γ → Real M} (a : Inside f) (d : LocalPred M P)
    (y : RV A Y) (z : RV A Z) (n : Num A I) :
    D A (fun t => follows P f (Y t) (Z t) (I t)) := by
  apply D.allN
  let i := Num.norm (V.last A)
  exact (i.lt n.up).imp ((d i).imp
    ((bitD z.up i).eq (bitD y.up ((FnV.fixed a).call i))))

theorem partial_price {V : Real M → Prop} (a : Inside f) (d : LocalPred M P)
    (w : ∀ i j, P i → P j → f i = f j → i = j) (t : Thin U b)
    (ext : ∀ y, V y → ∀ z, (∀ i, P i → bit z i = bit y (f i)) → U z) :
    Thin V b := by
  obtain ⟨E,u,g⟩ := t
  let C := fun n y => ∀ z, follows P f y z n → stage E b n z
  have r : ChoiceDef M C := by
    intro Γ A I Y n y
    apply D.allR
    let z := RV.view (IU823FO.V.last A)
    exact (followsD a d y.up z n.up).imp (stageD (RV.const _) (Num.const _) n.up z)
  have h : nested C :=
    fun p _ c z i => stage_mono p z (c z (fun j l => i j (tll l p)))
  have o (n) : Overt (C n) := by
    obtain ⟨m,l⟩ := finite_bound a n
    refine fun x t => ⟨S m,fun y e z k => t z ?_⟩
    intro i b v
    exact (k i b v).trans (e _ (ltS.mpr (l i b))).symm
  have k (n) : Thin (C n) b := by
    obtain ⟨f',s,y,q⟩ := partial_perm a d w n
    have p : Thin (stage E b n) b := ⟨E,u,fun z => stage_open z⟩
    exact (remap_price s q (stageR _ _ _) (stageL _ _ _) p).sub fun z c =>
      c _ (fun i _ v => by rw [remap_bit s,y i v])
  apply (union_price r h o k).sub
  intro y e
  let Q := fun n z => follows P f y z n → stage E b n z
  have q : ChoiceDef M Q := fun i z =>
    (followsD a d (RV.const y) z i).imp (stageD (RV.const _) (Num.const _) i z)
  have l (n) : Local n (Q n) := fun x z v j p => stageL _ _ _ _ _ v
    (j (fun i u h => (v i u).trans (p i u h)))
  have c (z) : ∃ n, Q n z := by
    by_cases p : ∀ i, P i → bit z i = bit y (f i)
    · obtain ⟨n,t⟩ := (covered E z b).mp (g _ (ext _ e _ p))
      exact ⟨n,fun _ => t⟩
    apply Classical.byContradiction
    exact fun i => p (fun j t => Classical.byContradiction fun o =>
      i ⟨S j,fun l => (o (l j (next _) t)).elim⟩)
  exact bounded_stage q l
    (fun _ _ a z u v => stage_mono a _ (u (fun _ l => v _ (tll l a)))) c

end FirstJump.Internal.Estimates
