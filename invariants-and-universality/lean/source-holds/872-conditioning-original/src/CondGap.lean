import CondThreshold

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

theorem cc_cancel (l : h.CBound r (S a) u b v d) (g : h.CBound r (S b) v a u d) :
    r ⊠ (u ⊞ v) ≼ d ⊞ d := by
  have e := h.st_add_le l g
  rw [h.vm_s,h.vm_s,h.vm_sum,h.vm_sum,h.st_swap _ d _ d,
    h.st_swap _ (r ⊠ u) _ (r ⊠ v),h.st_comm (r ⊠ b ⊠ v) (r ⊠ a ⊠ u),← h.vm_dis] at e
  exact (h.st_left _).mp e

theorem cc_gap (ready : h.CReady) (sa : M.Sub A h.tape)
    (p : VPart M A X Y) (l : h.CLe (S a) X b Y) (g : h.CLe (S b) Y a X) :
    h.TapeFull (fun x => ¬ M.E x A) := by
  intro j hj
  let k : BN M := ⟨_,h.ind.2 _ hj⟩
  have fk := h.df_space (h.df_nat k.property)
  obtain ⟨t,ct⟩ := h.vc_count fk
  let r := t ⊞ t
  let i := h.cprice r (S a) b
  let m := h.cprice r (S b) a
  have mi : m ≼ i ⊞ m := by rw [h.st_comm]; exact h.st_grow _ _
  have lm : i ⊞ m ≼ k ⊞ (i ⊞ m) := by rw [h.st_comm k]; exact h.st_grow _ _
  obtain ⟨O,n,U,W,cap,x,y⟩ := h.cc_both ready
    (A:=X) (B:=Y) (fun _ v => sa _ ((p.1 _).mpr (.inl v)))
    (fun _ v => sa _ ((p.1 _).mpr (.inr v))) (k ⊞ (i ⊞ m))
  obtain ⟨U',P,u,v,ru,cu,cv,rp,cp⟩ := h.cc_partition p x y
  obtain ⟨d,cd⟩ := h.vc_count (h.df_space (h.df_nat n.property))
  have a1 := l r _ _ _ _ _ _ _ (h.cc_weaken cap (st_trans (h.st_grow i m) lm)) cd ru cu y cv
  have b1 := g r _ _ _ _ _ _ _ (h.cc_weaken cap (st_trans mi lm)) cd y cv ru cu
  have le : t ⊠ (u ⊞ v) ≼ d := by
    have e := h.cc_cancel a1 b1
    unfold r at e
    rw [h.vm_sum] at e
    rcases h.st_lt_or d (t ⊠ (u ⊞ v)) with c|c
    · exact (h.st_not c ((h.st_mono _).mp (st_trans e ((h.st_left _).mpr (h.st_le c))))).elim
    exact c
  have fp := h.df_sub (h.df_space (h.df_nat n.property)) rp.1
  have price : M.DPrice k.val P (h.space n.val M.two) :=
    h.dprice_iff.mpr ((h.cc_room (h.cc_prod fk fp ct cp) cd).mpr le)
  obtain ⟨Q,cq,w⟩ := h.coin_prefix_price n.property rp.1 price
  obtain ⟨D,c,od,qd⟩ := h.cap_pair hj (h.cc_weaken cap (h.st_grow _ _)) cq
  refine ⟨D,c,?_⟩
  intro z hz no az
  obtain ⟨p,fp,pz⟩ := h.dyadic_restrict (h.nat_props n.property).1 (h.space_iff.mp hz)
  exact no (qd _ (w _ hz p ((rp.2 p z fp hz pz (fun e => no (od _ e))).mpr az) pz))

omit h in
theorem cc_inter (l : CMeas M F W m' A) (r : CMeas M F W m' B)
    (e : ∀ x, M.E x C ↔ M.E x A ∧ M.E x B) : CMeas M F W m' C := by
  refine ⟨fun _ a => l.1 _ ((e _).mp a).1,?_⟩
  intro x y u cx yw s xu yu
  obtain ⟨a,b⟩ := (e _).mp cx
  exact (e _).mpr ⟨l.2 _ _ _ a yw s xu yu,r.2 _ _ _ b yw s xu yu⟩

omit h in
theorem cc_whole (p : CPieces M D A X Y) : VPart M A X Y := by
  constructor
  · intro x
    rw [p.1,p.2]
    exact ⟨fun a => (Classical.em (M.E x D)).elim (fun v => .inl ⟨a,v⟩)
      (fun v => .inr ⟨a,v⟩),fun v => v.elim And.left And.left⟩
  exact fun _ x y => ((p.2 _).mp y).2 ((p.1 _).mp x).2

omit h in
theorem cc_opposite (p : CPieces M D A X Y) (sa : M.Sub A W)
    (comp : ∀ x, M.E x B ↔ M.E x W ∧ ¬ M.E x D) : CPieces M B A Y X := by
  constructor
  · intro z
    rw [p.2,comp]
    exact ⟨fun v => ⟨v.1,sa _ v.1,v.2⟩,fun v => ⟨v.1,v.2.2⟩⟩
  intro z
  rw [p.1,comp]
  exact ⟨fun v => ⟨v.1,fun w => w.2 v.2⟩,fun v =>
    ⟨v.1,Classical.byContradiction fun e => v.2 ⟨sa _ v.1,e⟩⟩⟩

theorem cc_separate (ready : h.CReady) (f : h.TapeLusin W F)
    (comp : ∀ x, M.E x B ↔ M.E x W ∧ ¬ M.E x D)
    (l : h.CThreshold F W m' D (S a) b H) (r : h.CThreshold F W m' B (S b) a J) :
    h.TapeFull (fun x => ¬ (M.E x H ∧ M.E x J)) := by
  obtain ⟨A,e⟩ := h.sep H (fun x => M.E x J) (by zf_form)
  have ma := cc_inter l.1 r.1 e
  obtain ⟨X,Y,p⟩ := h.cc_pieces D A
  have g := (l.2 _ _ _ ma p).1 (fun _ z => ((e _).mp z).1)
  have v := (r.2 _ _ _ ma (cc_opposite p ma.1 comp)).1 (fun _ z => ((e _).mp z).2)
  intro k hk
  obtain ⟨O,cap,w⟩ := h.cc_gap ready (fun _ z => f.sub _ (ma.1 _ z)) (cc_whole p) g v _ hk
  exact ⟨O,cap,fun x hx no c => w x hx no ((e _).mpr c)⟩

end
end IU872.ZF.Ops.Model
