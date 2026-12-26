import CondRun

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

theorem cc_union_bound (fi : h.DFin I) (fx : h.DFin X)
    (typed : ∀ i x, M.App A i x → M.E x X)
    (each : ∀ i, M.E i I → ∃ Y, ∃ y : BN M, (∀ x, M.E x Y ↔ M.App A i x) ∧
      VC M Y y.val ∧ y ⊠ r ≼ d) (ci : VC M I i.val) :
    ∃ U, ∃ u : BN M, CBag M I A U ∧ VC M U u.val ∧ u ⊠ r ≼ i ⊠ d := by
  obtain ⟨T,t⟩ := h.cc_mul_graph
  let P := fun J => M.Sub J I → ∃ U u j, CBag M J A U ∧ VC M U u ∧ VC M J j ∧
    ∃ a b, M.App T (M.op u r.val) a ∧ M.App T (M.op j d.val) b ∧ M.Sub a b
  have get {J} (p : P J) (s : M.Sub J I) :
      ∃ U, ∃ u j : BN M, CBag M J A U ∧ VC M U u.val ∧ VC M J j.val ∧ u ⊠ r ≼ j ⊠ d := by
    obtain ⟨U,u,j,v,cu,cj,a,b,e,f,l⟩ := p s
    rw [(t ⟨u,cu.1⟩ r _).mp e,(t ⟨j,cj.1⟩ d _).mp f] at l
    exact ⟨U,⟨u,cu.1⟩,⟨j,cj.1⟩,v,cu,cj,l⟩
  suffices p : P I by
    obtain ⟨U,u,j,v,cu,cj,l⟩ := get p (fun _ x => x)
    exact ⟨U,u,v,cu,by rwa [h.vc_eq ci cj]⟩
  refine h.df_ind fi P (by unfold P CBag VC Lists Injects IsFun Sub;zf_form) ?_ ?_
  · intro _
    exact ⟨M.zero,_,_,(fun _ => ⟨fun x => (h.empty x).elim,fun ⟨_,x,_⟩ => (h.empty x).elim⟩),
      h.cc_zero,h.cc_zero,_,_,(t Z r _).mpr rfl,(t Z d _).mpr rfl,by rw [h.vm_zz,h.vm_zz];exact fun _ v => v⟩
  intro J z K ih ne add sk
  obtain ⟨U,u,j,b,cu,cj,l⟩ := get ih (fun _ x => sk _ ((add _).mpr (.inl x)))
  obtain ⟨Y,y,e,cy,p⟩ := each z (sk _ ((add _).mpr (.inr rfl)))
  obtain ⟨W,w⟩ := h.cc_bag typed K
  have fw := h.df_sub (B:=W) fx (by
    intro x xw
    obtain ⟨_,_,a⟩ := (w _).mp xw
    exact typed _ _ a)
  obtain ⟨v,cv⟩ := h.vc_count fw
  have le := h.cc_scatter fw cv cu cy (by
    intro x xw
    obtain ⟨i,ik,a⟩ := (w _).mp xw
    rcases (add _).mp ik with ij|rfl
    · exact .inl ((b _).mpr ⟨i,ij,a⟩)
    exact .inr ((e _).mpr a))
  have bd : v ⊠ r ≼ S j ⊠ d := by
    refine st_trans (h.vm_mono _ le) ?_
    rw [h.vm_sum,h.vm_ss]
    exact h.st_add_le l p
  obtain ⟨g,lg⟩ := cj.2
  exact ⟨W,_,_,w,cv,⟨(S j).property,h.list_add lg ne add⟩,_,_,
    (t v r _).mpr rfl,(t (S j) d _).mpr rfl,bd⟩

theorem cc_thin (fi : h.DFin I) (ci : VC M I i.val)
    (cd : VC M (h.space n.val M.two) d.val) (ct : VC M (h.space k.val M.two) t.val)
    (g : M.IsFun G I (M.pow (h.space n.val M.two))) (ri : t ⊠ S i ≼ r) :
    ∃ O, h.PrefixCap k.val h.tape O ∧ ∀ x p j U, M.E x h.tape → ¬ M.E x O →
      M.Sub p x → M.App G j U → M.E p U → ∀ u : BN M, VC M U u.val → d ≼ u ⊠ r := by
  obtain ⟨T,tb⟩ := h.cc_mul_graph
  let small := fun U => ∃ u a, VC M U u ∧ M.App T (M.op u r.val) a ∧ M.E a d.val
  obtain ⟨A,_,e⟩ := h.graph I (h.space n.val M.two)
    (fun j x => ∃ U, M.App G j U ∧ M.E x U ∧ small U)
    (by unfold small VC Lists Injects IsFun;zf_form)
  have each (j) (hj : M.E j I) : ∃ Y, ∃ y : BN M, (∀ x, M.E x Y ↔ M.App A j x) ∧
      VC M Y y.val ∧ y ⊠ r ≼ d := by
    obtain ⟨U,hU,ju,_⟩ := g.2 _ hj
    by_cases l : small U
    · obtain ⟨u,a,cu,ua,ad⟩ := l
      refine ⟨U,⟨u,cu.1⟩,?_,cu,h.st_le ?_⟩
      · intro x
        rw [e]
        refine ⟨fun v => ⟨hj,h.pow.mp hU _ v,U,ju,v,u,a,cu,ua,ad⟩,?_⟩
        rintro ⟨_,_,_,v,w,_⟩
        obtain rfl := h.app_unique g ju v
        exact w
      rwa [(tb ⟨u,cu.1⟩ r _).mp ua] at ad
    refine ⟨M.zero,Z,?_,h.cc_zero,by rw [h.vm_zz];exact h.st_zle _⟩
    intro x
    rw [e]
    refine ⟨fun v => (h.empty v).elim,?_⟩
    rintro ⟨_,_,_,v,_,s⟩
    obtain rfl := h.app_unique g ju v
    exact (l s).elim
  have fx := h.df_space (h.df_nat n.property)
  obtain ⟨B,b,bg,cb,bd⟩ := h.cc_union_bound fi fx (fun _ _ v => ((e _ _).mp v).2.1) each ci
  have sb : M.Sub B (h.space n.val M.two) := by
    intro p hp
    obtain ⟨_,_,v⟩ := (bg _).mp hp
    exact ((e _ _).mp v).2.1
  have le : t ⊠ b ≼ d := by
    apply h.vm_cancel (c:=S i) (h.st_lts.mpr (h.st_zle _))
    rw [h.vm_comm t,h.vm_assoc,h.vm_comm d]
    have a := h.vm_mono b ri
    rw [h.vm_comm _ b,h.vm_comm r b] at a
    exact st_trans a (st_trans bd (h.vm_mono d (h.st_le (h.st_lts.mpr (fun _ v => v)))))
  obtain ⟨O,co,p⟩ := h.coin_prefix_price n.property sb (h.dprice_iff.mpr
    ((h.cc_room (h.cc_prod (h.df_space (h.df_nat k.property)) (h.df_sub fx sb) ct cb) cd).mpr le))
  refine ⟨O,co,?_⟩
  intro x y j U hx no yx ju yu u cu
  rcases h.st_lt_or (u ⊠ r) d with lt|lt
  · obtain ⟨ji,hu⟩ := h.app_mem g ju
    exact (no (p x hx y ((bg _).mpr ⟨j,ji,(e _ _).mpr
      ⟨ji,h.pow.mp hu _ yu,U,ju,yu,_,_,cu,(tb u r _).mpr rfl,lt⟩⟩) yx)).elim
  exact lt

end
end IU872.ZF.Ops.Model
