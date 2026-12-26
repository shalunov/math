import CondRescale

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 12000000
noncomputable section
local infixl:65 " ⊞ " => h.stakeAdd
local infix:50 " ≼ " => stakeLe
local infix:50 " ≺ " => stakeLt
local notation "Z" => h.bz
local notation "S" => h.bs
variable {a b c d e f g i j k l n m z p q r s t u v w x y : BN M}
local infixl:70 " ⊠ " => h.vmul
local instance : Std.Associative h.stakeAdd := ⟨h.st_assoc⟩
local instance : Std.Commutative h.stakeAdd := ⟨h.st_comm⟩
local instance : Std.Associative h.vmul := ⟨h.vm_assoc⟩
local instance : Std.Commutative h.vmul := ⟨h.vm_comm⟩
local instance : Trans (stakeLe (M:=M)) (stakeLe (M:=M)) (stakeLe (M:=M)) := ⟨st_trans⟩
variable {A B C D F G H I K L O Q R X Y U W J T P E' Z' : V}
include h


variable {i' j' m' n' x' y' z' u' v' : V}

variable {R' W' K' L' : V}

theorem cc_log_mono (log : h.CLog R D x' m.val t.val l.val G)
    (mj : m ≼ j) (jl : j ≼ l) (u : M.App G j.val a.val) (v : M.App G l.val b.val) : a ≼ b := by
  let P := fun i => M.Sub j.val i → M.Sub i l.val → ∀ w, M.App G i w → M.Sub a.val w
  have mid {i : BN M} (ji : j ≼ i) (il : i ≼ l) (p : P i.val) : P (S i).val := by
    intro _ sl w gw
    obtain ⟨y,z,_,_,g,q,gy,gz,_,_,hg,_,sq,step⟩ := log.2.2 _ (h.st_sle.mp (show S i ≼ l from sl)) (st_trans mj ji)
    obtain rfl := h.app_unique log.1 gz gw
    let g' : BN M := ⟨g,hg⟩
    let y' : BN M := ⟨y,(h.app_mem log.1 gy).2⟩
    rw [h.vm_val g' g' sq] at step
    rw [h.st_val y' _ step]
    exact fun _ t => (h.st_grow y' (g' ⊠ g')) _ (p ji il y gy _ t)
  suffices p : P l.val from p jl (fun _ e => e) _ v
  refine h.nat_ind P (by unfold P Sub;zf_form) ?_ ?_ l.property
  · intro jz _ w gw
    have eq := h.st_antisymm (b:=Z) jz (h.st_zle _)
    subst j
    rw [← h.app_unique log.1 u gw]
    exact fun _ e => e
  intro i hi ih
  let k : BN M := ⟨i,hi⟩
  intro js sl w gw
  change j ≼ S k at js
  change S k ≼ l at sl
  rcases h.st_lt_or k j with lt|le
  · have eq := h.st_antisymm js (h.st_sle.mpr lt)
    subst j
    rw [← h.app_unique log.1 u gw]
    exact fun _ e => e
  exact mid le (st_trans (h.st_le (h.st_lts.mpr (fun _ e => e))) sl) ih js sl w gw


theorem cc_coarsen (c : h.CForecast F W L R K) (c' : h.CForecast G W' L R' K')
    (co : h.CCoherent R) (co' : h.CCoherent R') (xw : M.E x' W) (xy : M.E x' W')
    (pq : S (S Z) ≼ q) (mj : m ≼ j) (jl : j ≼ l)
    (endv : h.CLimit R R' x' m l (t ⊠ q)) : h.CLimit R R' x' m j t := by
  obtain ⟨D,b,lg,db,bd⟩ := endv
  have pos : Z ≺ q := h.st_sle.mp (st_trans (h.st_le (h.st_lts.mpr (fun _ v => v))) pq)
  obtain ⟨H,hist⟩ := h.cc_sum_graph_at R R' x' m t
  obtain ⟨T,tb⟩ := h.cc_mul_graph
  let P := fun n => ∃ u v w, M.E u M.N ∧ M.E v M.N ∧ M.App H n u ∧ M.App D n v ∧
    M.App T (M.op u (q ⊠ q).val) w ∧ M.Sub w v
  have get {n : BN M} (p : P n.val) :
      ∃ u v : BN M, M.App H n.val u.val ∧ M.App D n.val v.val ∧ u ⊠ (q ⊠ q) ≼ v := by
    obtain ⟨u,v,w,hu,hv,uh,vd,eq,le⟩ := p
    rw [(tb ⟨u,hu⟩ _ _).mp eq] at le
    exact ⟨⟨u,hu⟩,⟨v,hv⟩,uh,vd,le⟩
  have base : P m.val := by
    obtain ⟨B,log,app⟩ := h.cc_log_zero R R' x' m.val t.val
    exact ⟨_,_,_,(Z).property,(Z).property,(hist m Z).mpr ⟨B,log,app⟩,lg.2.1,(tb Z _ _).mpr rfl,
      by rw [h.vm_zz];exact fun _ e => e⟩
  have step (i : BN M) (mi : m ≼ i) (il : i ≺ l) (prev : P i.val) : P (S i).val := by
    obtain ⟨u,v,hu,hv,le⟩ := get (n:=i) prev
    obtain ⟨A,log,app⟩ := (hist i u).mp hu
    obtain ⟨v0,w,a,b,g,p,v',w',ra,rb,hg,tr,sq,add⟩ := lg.2.2 _ il mi
    obtain eq := h.app_unique lg.1 v' hv
    subst v0
    let a' : BN M := ⟨a,(h.app_mem c.score ra).2⟩
    let b' : BN M := ⟨b,(h.app_mem c'.score rb).2⟩
    let g' : BN M := ⟨g,hg⟩
    obtain ⟨_,x,_,sc⟩ := c.grid _ i.property t x' xw
    obtain ⟨_,y,_,sc'⟩ := c'.grid _ i.property t x' xy
    obtain ⟨d,trim⟩ := h.cc_trim x y
    have cx := co _ _ i.property t q x a' pos sc ra
    have cy := co' _ _ i.property t q y b' pos sc' rb
    have bnd := h.cc_down trim (f:=g') tr cx cy pq
    obtain ⟨A',log',end'⟩ := h.cc_log_step log app sc sc' trim
    rw [h.vm_val g' g' sq] at add
    rw [h.st_val v _ add] at w'
    refine ⟨_,_,_,(u ⊞ d ⊠ d).property,(v ⊞ g' ⊠ g').property,
      (hist (S i) _).mpr ⟨A',log',end'⟩,w',(tb _ _ _).mpr rfl,?_⟩
    exact show (u ⊞ d ⊠ d) ⊠ (q ⊠ q) ≼ v ⊞ g' ⊠ g' by
      rw [h.vm_sum]
      exact h.st_add_le le bnd
  have done : m ≼ j → j ≼ l → P j.val := by
    refine h.nat_ind (fun i => M.Sub m.val i → M.Sub i l.val → P i)
      (by unfold P Sub;zf_form) ?_ ?_ j.property
    · intro mz _
      have eq := h.st_antisymm (a:=m) (b:=Z) mz (h.st_zle _)
      exact (congrArg P (congrArg Subtype.val eq)) ▸ base
    intro i hi ih ms sl
    let z : BN M := ⟨i,hi⟩
    change m ≼ S z at ms
    change S z ≼ l at sl
    rcases h.st_lt_or z m with lt|le
    · have eq := h.st_antisymm ms (h.st_sle.mpr lt)
      exact (congrArg P (congrArg Subtype.val eq)) ▸ base
    exact step z le (h.st_sle.mp sl) (ih le (h.st_le (h.st_sle.mp sl)))
  obtain ⟨u,v,hu,hv,le⟩ := get (n:=j) (done mj jl)
  obtain ⟨A,log,w⟩ := (hist _ _).mp hu
  refine ⟨A,u,log,w,h.vm_cancel (h.vm_pos pos pos) ?_⟩
  rw [show t ⊠ t ⊠ (q ⊠ q) = t ⊠ q ⊠ (t ⊠ q) by ac_rfl]
  exact st_trans le (st_trans (h.cc_log_mono lg mj jl hv db) bd)


theorem cc_series_all (c : h.CForecast F W L R K) (c' : h.CForecast G W' L R' K')
    (co : h.CCoherent R) (co' : h.CCoherent R') (xw : M.E x' W) (xy : M.E x' W')
    (freq : h.CFrequent R R' x' m) :
    ∀ j t : BN M, m ≼ j → Z ≺ t → h.CLimit R R' x' m j t := by
  intro j t mj pt
  obtain ⟨l,s,le,_,sc,lim⟩ := freq (j ⊞ (t ⊞ t))
  have tl : t ⊞ t ≼ l := st_trans (by rw [h.st_comm j];exact h.st_grow _ _) le
  have tt : Z ≺ t ⊞ t := (h.st_grow t t) _ pt
  obtain ⟨q,rfl⟩ := sc.2 _ tl tt
  have pq : Z ≺ q := by
    rcases h.st_lt_or Z q with u|u
    · exact u
    have hz := h.st_antisymm u (h.st_zle _)
    have ps := sc.1
    rw [hz,h.vm_z] at ps
    exact (h.empty ps).elim
  have q2 := h.st_add_le (h.st_sle.mpr pq) (h.st_sle.mpr pq)
  rw [h.st_succ,h.st_zero] at q2
  rw [h.vm_sum,← h.vm_dis] at lim
  exact h.cc_coarsen c c' co co' xw xy q2 mj (st_trans (h.st_grow j _) le) lim

def CSeriesAt (R D x : V) (m : BN M) :=
  ∀ l t : BN M, m ≼ l → Z ≺ t → h.CLimit R D x m l t

end
end IU872.ZF.Ops.Model
