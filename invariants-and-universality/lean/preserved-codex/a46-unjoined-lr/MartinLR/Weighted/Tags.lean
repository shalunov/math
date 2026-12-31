import MartinLR.Weighted.Increments
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}
open Shift
variable {F L : Table M} {D : Real M} {P Q : N M → Prop}

def units (P : N M → Prop) (x l : N M) :=
  tally (fun j => P (cp x (cp l j))) (pow (S l))
def allocation (P : N M → Prop) (x s : N M) :=
  collect (units P x) s

theorem unitsD (d : LocalPred M P) (u : Num A i) (v : Num A j) :
    Num A (fun z => units P (i z) (j z)) :=
  tallyD (P:=fun z a => P (cp (i z) (cp (j z) a)))
    (d (u.up.cp (v.up.cp (Num.norm (V.last _))))) (powD v.s)
theorem unitsIn (d : LocalPred M P) (x : N M) : Inside (units P x) :=
  graph_exists (unitsD d (Num.const _) (Num.norm (V.root M)))
theorem allocD (d : LocalPred M P) (u : Num A i) (v : Num A j) :
    Num A (fun z => allocation P (i z) (j z)) :=
  collectD (F:=fun z => units P (i z)) v (unitsD d u.up (Num.norm (V.last _)))
theorem allocCols (d : LocalPred M P) (n t : N M) :
    Inside (fun w => allocation P (cp n w) t) :=
  graph_exists (allocD d ((Num.const _).cp (Num.norm (V.root M))) (Num.const _))
theorem allocRows (d : LocalPred M P) (t : N M) :
    Inside (fun n => row (allocation P) n t) := by
  let u := Num.norm (V.root M)
  refine graph_exists (sigmaD (F:=fun z w => allocation P (cp (asN M z) w) t)
    (lastD u).s ?_)
  exact allocD d (u.up.cp (Num.norm (V.last _))) (Num.const _)

theorem units_mono (d : LocalPred M P) (e : LocalPred M Q) (x l : N M)
    (u : ∀ j, j < pow (S l) → P (cp x (cp l j)) → Q (cp x (cp l j))) :
    units P x l ≤ units Q x l :=
  tally_mono (fun v => d ((Num.const _).cp ((Num.const _).cp v)))
    (fun v => e ((Num.const _).cp ((Num.const _).cp v))) u

theorem alloc_mono (d : LocalPred M P) (e : LocalPred M Q) (x t : N M)
    (u : ∀ i, P i → Q i) : allocation P x t ≤ allocation Q x t :=
  collect_mono (unitsIn d _) (unitsIn e _) fun l _ => units_mono d e _ l fun _ _ => u _

theorem alloc_step (d : LocalPred M P) (x t : N M) :
    ev (allocation P x t) ≤ allocation P x (S t) := by
  rw [allocation,allocation,collectS (unitsIn d _)]
  exact leP _ _

theorem Semimeasure.tag_units (u : Semimeasure X L) (v : TLe D X) (n w l : N M) :
    Weighted.units (TrueTag L D) (cp n w) l = if w = Cyl D n then increment L n l else 0 := by
  have d : LocalPred M (TrueTag L D) := (u.check v).localPred
  have c := tally_card (P:=fun j => TrueTag L D (tag n w l j))
    (fun j => d ((Num.const (cp n w)).cp ((Num.const l).cp j))) (pow (S l))
  split
  · rename_i h
    have e : (fun j => TrueTag L D (tag n w l j) ∧ j < pow (S l)) =
        (fun j => j < increment L n l) := by
      funext j
      rw [tag_iff]
      exact propext ⟨fun p => p.1.2,fun q => ⟨⟨h,q⟩,tll q (u.units _ _)⟩⟩
    rw [e] at c
    exact c.eq (segment_card _)
  rename_i h
  exact c.eq (Card.zero fun _ a => h ((tag_iff _ _ _ _ _ _).mp a.1).1)

theorem Semimeasure.tag_price (u : Semimeasure X L) (v : TLe D X) (n w t : N M) :
    allocation (TrueTag L D) (cp n w) t = if w = Cyl D n then L n t else 0 := by
  have d := unitsIn (u.check v).localPred (cp n w)
  by_cases h : w = Cyl D n
  · rw [ite_eq_left h,allocation,show Weighted.units (TrueTag L D) (cp n w) = increment L n from
      funext fun l => (u.tag_units v n w l).trans (ite_eq_left h)]
    exact u.recombine _ _
  rw [ite_eq_right h,allocation]
  apply IU823FO.D.ind (r:=fun s => collect (Weighted.units (TrueTag L D) (cp n w)) s = 0) _ _ _ t
  · exact (collectD (Num.norm (V.root M)) (FnV.fixed d)).eq (Num.const _)
  · exact collect0 d
  intro i r
  rw [collectS d,r,u.tag_units v,ite_eq_right h,ev,p0,p0]

theorem singleton_sigma (d : Inside a) (n : N M) (e : ∀ j, j ≠ w → a j = 0) :
    sigma n a ≤ a w := by
  have u := sigma_single (i:=w) d (inside_const 0) (a w)
    (fun j h => .inl (e j h)) (by rw [zp]; exact refl _) n
  change sigma n a ≤ plus (times n 0) (a w) at u
  rwa [times_zero,zp] at u

/-- Finite sum of all true tags, grouped first by length and then by word.
A tag at depth S l has cost 2^(-l-1). -/
theorem true_budget (u : Semimeasure X L) (v : TLe D X) :
    BoundedMass (allocation (TrueTag L D)) 1 := by
  intro h t
  have d : LocalPred M (TrueTag L D) := (u.check v).localPred
  apply ll (b:=sigma h (fun n => L n t)) _ (u.bound h t)
  apply sigma_mono (allocRows d _) (u.comp.read ident (kon _)).1
  intro n _
  have s := singleton_sigma (w:=Cyl D n) (allocCols d n t) (S (lastWord n)) (by
    intro j r
    rw [u.tag_price v,ite_eq_right r])
  rw [u.tag_price v,ite_eq_left rfl] at s
  exact s

end MartinLR.Weighted
