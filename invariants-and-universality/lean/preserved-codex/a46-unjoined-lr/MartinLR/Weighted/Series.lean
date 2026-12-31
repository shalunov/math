import MartinLR.Weighted.Ordering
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
variable {F L : Table M} {D : Real M}

def Rising (F : Table M) :=
  ∀ x s t, s ≤ t → stretch (F x s) t ≤ stretch (F x t) s

def row (F : Table M) (n t : N M) :=
  sigma (S (lastWord n)) (fun w => F (cp n w) t)

def BoundedMass (F : Table M) (C : N M) :=
  ∀ h t, sigma h (fun n => row F n t) ≤ stretch C t

def cost (L : Table M) (D : Real M) (G : Fn M) (s n : N M) :=
  times (look (G n) (Cyl D n)) (L n s)

def Summable (L : Table M) (D : Real M) (G : Fn M) (C : N M) :=
  ∀ h s, sigma h (cost L D G s) ≤ stretch C s

theorem sigma_scale (c : N M) (u : Inside a) (h : N M) :
    sigma h (fun i => stretch (a i) c) = stretch (sigma h a) c := by
  simpa only [power_left] using sigma_times (pow c) u h

theorem scale_inside (c : N M) (u : Inside a) :
    Inside (fun i => stretch (a i) c) :=
  graph_exists (stretchD ((FnV.fixed u).call (Num.norm (V.root M))) (Num.const _))

theorem scale_trans {r : N M} (u : stretch x q ≤ stretch y p)
    (v : stretch y r ≤ stretch z q) : stretch x r ≤ stretch z p := by
  apply cancel_stretch (n:=q)
  rw [stretch_swap x,stretch_swap z]
  apply ll (stretch_mono r u)
  rw [stretch_swap y]
  exact stretch_mono p v

theorem simultaneous {P : N M → N M → Prop} (d : SeqDef M P) (n : N M)
    (u : ∀ i, i < n → ∃ t, P i t)
    (r : ∀ i s t, s ≤ t → P i s → P i t) :
    ∃ t, ∀ i, i < n → P i t := by
  have e : Inside (fun i => minim (P i)) := graph_exists
    (minD (P:=fun z => P (asN M z)) (d (Num.norm (V.root M)).up (Num.norm (V.last _))))
  obtain ⟨t,w⟩ := finite_bound e n
  exact ⟨t,fun i v => r i _ _ (w i v) (min_spec (d.row i) (u i v)).1⟩

theorem lastD (u : Num A i) : Num A (fun z => lastWord (i z)) :=
  (FnV.fixed (lastWordPC (ident (o:=bit (view M M.empty)))).1).call u

theorem Effective.rowD (f : Effective B F) (u : Num A i) (r : Num A j) :
    Num A (fun z => row F (i z) (j z)) :=
  sigmaD (F:=fun z w => F (cp (i z) w) (j z)) (lastD u).s
    (f.atD (u.up.cp (Num.norm (V.last _))) r.up)
theorem Effective.columns (f : Effective B F) (n t : N M) :
    Inside (fun w => F (cp n w) t) :=
  graph_exists (f.atD ((Num.const _).cp (Num.norm (V.root M))) (Num.const _))
theorem Effective.rows (f : Effective B F) (t : N M) :
    Inside (fun n => row F n t) :=
  graph_exists (f.rowD (Num.norm (V.root M)) (Num.const _))
theorem Effective.rise (f : Effective B F) (r : Rising F) (n : N M) (u : s ≤ t) :
    stretch (row F n s) t ≤ stretch (row F n t) s := by
  unfold row
  rw [←sigma_scale _ (f.columns _ _),←sigma_scale _ (f.columns _ _)]
  exact sigma_mono (scale_inside _ (f.columns _ _)) (scale_inside _ (f.columns _ _))
    fun w _ => r _ _ _ u

theorem count_charge {P : N M → Prop} (d : LocalPred M P) (a' : Inside a)
    (p h : N M) (u : ∀ j, P j → p ≤ a j) :
    times (tally P h) p ≤ sigma h a := by
  have e : Step (M:=M) (fun j z => if P j then S z else z) :=
    fun j z => Num.cond (d j) z.s z
  apply D.ind (r:=fun k => times (tally P k) p ≤ sigma k a) _ _ _ h
  · let k := Num.norm (V.root M)
    exact (timesD (tallyD (P:=fun _ => P) (d (Num.norm (V.last _))) k)
      (Num.const _)).le (sigmaD k (FnV.fixed a'))
  · rw [tally,iter_zero _ e,times0,sigma0 a']
    exact refl _
  intro k ih
  rw [sigmaS a',tally,iter_succ _ e]
  split
  · rename_i l
    rw [timesS]
    exact sum_mono ih (u k l)
  exact ll ih (leP _ _)

theorem Effective.initial_charge (f : Effective B F) (n w t p q : N M)
    (u : ∀ v, Initial F n w v → p ≤ stretch (F (cp n v) t) q) :
    times (rank F n w) p ≤ stretch (row F n t) q := by
  have e : (fun i => Initial F n w i ∧ i < S (lastWord n)) = Initial F n w := by
    funext i
    exact propext ⟨And.left,fun a => ⟨a,ltS.mpr (level_le _ _ a.1)⟩⟩
  have k := tally_card (f.initial n w) (S (lastWord n))
  rw [e] at k
  rw [←k.eq (f.card n w),row,←sigma_scale _ (f.columns _ _)]
  exact count_charge (f.initial n w) (scale_inside _ (f.columns _ _)) p _ u

theorem Effective.rank_charge (f : Effective B F) (r : Rising F)
    (e : ∀ p q, Above L n p q → Above F (cp n w) p q) (s : N M) :
    ∃ t, stretch (times (rank F n w) (L n s)) t ≤ stretch (row F n t) (S s) := by
  by_cases z : L n s = 0
  · refine ⟨0,?_⟩
    rw [z,times_zero,stretch_zero]
    exact zle _
  have pos : 0 < L n s := (total _ _).resolve_left (fun h => z (anti h (zle _)))
  have e' : Above F (cp n w) (L n s) (S s) := by
    apply e
    refine ⟨s,?_⟩
    rw [stretch_s]
    have h := stretch_lt s pos
    have v : stretch 0 s = 0 := by rw [←power_left,times_zero]
    rw [v] at h
    simpa only [p0] using strictR (stretch (L n s) s) h
  let P := fun v t => Initial F n w v → stretch (L n s) t ≤ stretch (F (cp n v) t) (S s)
  have d : SeqDef M P := fun u v => (f.initial n w u).imp
    ((stretchD (Num.const _) v).le (stretchD (f.atD ((Num.const _).cp u) v) (Num.const _)))
  obtain ⟨t,g⟩ := simultaneous d (S (lastWord n)) (by
    intro v _
    by_cases h : Initial F n w v
    · obtain ⟨t,k⟩ := h.2.1 _ _ e'
      exact ⟨t,fun _ => .inr k⟩
    exact ⟨0,fun p => (h p).elim⟩)
    (fun _ _ _ l h a => scale_trans (h a) (r _ _ _ l))
  refine ⟨t,?_⟩
  rw [times_comm,←times_shift,times_comm]
  exact f.initial_charge _ _ _ _ _ fun v l => g v (ltS.mpr (level_le _ _ l.1)) l

theorem Effective.costIn {G : Fn M} (l : Effective X L) (g : Inside G) (D : Real M)
    (s : N M) : Inside (cost L D G s) := by
  let i := Num.norm (V.root M)
  exact graph_exists (timesD (((FnV.fixed g).call i).look (cylD (RV.const _) i))
    (l.atD i (Num.const _)))

/-- A uniform finite-horizon inequality. A factor of two allows the comparison
to use strictly open cuts without assuming that a supremum is attained. -/
theorem weighted_series {C : N M} (l : Effective X L) (f : Effective B F)
    (r : Rising F) (b : BoundedMass F C)
    (e : ∀ n p q, Above L n p q → Above F (cp n (Cyl D n)) p q) :
    Summable L D (orderCode F) (ev C) := by
  intro h s
  let a := cost L D (orderCode F) s
  have ia : Inside a := l.costIn f.code.1 D s
  let P := fun n t => stretch (a n) t ≤ stretch (row F n t) (S s)
  have d : SeqDef M P := fun u v => (stretchD ((FnV.fixed ia).call u) v).le
    (stretchD (f.rowD u v) (Num.const _))
  have k (n : N M) : ∃ t, P n t := by
    unfold P a cost
    rw [f.decode (show Level n (Cyl D n) from ⟨_,rfl⟩)]
    exact f.rank_charge r (e n) _
  obtain ⟨t,g⟩ := simultaneous d h (fun n _ => k n)
    (fun _ _ _ u h => scale_trans h (f.rise r _ u))
  have o := sigma_mono (n:=h) (scale_inside t ia) (scale_inside (S s) (f.rows t)) g
  rw [sigma_scale _ ia,sigma_scale _ (f.rows _)] at o
  have z := ll o (stretch_mono _ (b h t))
  rw [stretch_swap C,stretch_s C,←stretch_add] at z
  exact cancel_stretch z

end MartinLR.Weighted
