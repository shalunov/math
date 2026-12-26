import CondCofinal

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

theorem cc_mono (ready : h.CReady) (sx : M.Sub X h.tape) (sy : M.Sub Y h.tape)
    (l : h.CLe a X b Y) (ca : c ≼ a) (bd : b ≼ d) : h.CLe c X d Y := by
  apply h.cc_intro
  intro r k
  let p := h.cprice r a b
  obtain ⟨O,n,U,W,cap,x,y⟩ := h.cc_both ready sx sy (p ⊞ k)
  have fx := h.df_space (h.df_nat n.property)
  obtain ⟨m,cm⟩ := h.vc_count fx
  obtain ⟨u,cu⟩ := h.vc_count (h.df_sub fx x.1)
  obtain ⟨v,cv⟩ := h.vc_count (h.df_sub fx y.1)
  have kl : k ≼ p ⊞ k := by rw [h.st_comm];exact h.st_grow _ _
  refine ⟨_,_,_,_,_,_,_,h.cc_weaken cap kl,cm,x,cu,y,cv,?_⟩
  have e := l _ _ _ _ _ _ _ _ (h.cc_weaken cap (h.st_grow p k)) cm x cu y cv
  unfold CBound at e ⊢
  rw [h.vm_comm r a,h.vm_comm r b] at e
  rw [h.vm_comm r c,h.vm_comm r d]
  exact st_trans (h.vm_mono u (h.vm_mono r ca))
    (st_trans e ((h.st_mono _).mpr (h.vm_mono v (h.vm_mono r bd))))

theorem cc_scaled (ready : h.CReady) (sx : M.Sub X h.tape) (sy : M.Sub Y h.tape)
    (pq : Z ≺ q) : h.CLe (a ⊠ q) X (b ⊠ q) Y ↔ h.CLe a X b Y := by
  constructor
  · intro l
    apply h.cc_intro
    intro r k
    let p := h.cprice r (a ⊠ q) (b ⊠ q)
    obtain ⟨O,n,U,W,cap,x,y⟩ := h.cc_both ready sx sy (p ⊞ k)
    have fx := h.df_space (h.df_nat n.property)
    obtain ⟨m,cm⟩ := h.vc_count fx
    obtain ⟨u,cu⟩ := h.vc_count (h.df_sub fx x.1)
    obtain ⟨v,cv⟩ := h.vc_count (h.df_sub fx y.1)
    have kl : k ≼ p ⊞ k := by rw [h.st_comm];exact h.st_grow _ _
    refine ⟨_,_,_,_,_,_,_,h.cc_weaken cap kl,cm,x,cu,y,cv,?_⟩
    have e := l _ _ _ _ _ _ _ _ (h.cc_weaken cap (h.st_grow p k)) cm x cu y cv
    have le := h.vm_mono m (h.st_sle.mpr pq)
    rw [h.vm_ss,h.vm_zz,h.st_zadd,h.vm_comm q] at le
    unfold CBound at e ⊢
    apply h.vm_cancel pq
    rw [h.vm_sum,show r ⊠ a ⊠ u ⊠ q = r ⊠ (a ⊠ q) ⊠ u by ac_rfl,
      show r ⊠ b ⊠ v ⊠ q = r ⊠ (b ⊠ q) ⊠ v by ac_rfl]
    exact st_trans e ((h.st_left _).mpr le)
  intro l
  apply h.cc_intro
  intro r k
  let p := h.cprice (r ⊠ q) a b
  obtain ⟨O,n,U,W,cap,x,y⟩ := h.cc_both ready sx sy (p ⊞ k)
  have fx := h.df_space (h.df_nat n.property)
  obtain ⟨m,cm⟩ := h.vc_count fx
  obtain ⟨u,cu⟩ := h.vc_count (h.df_sub fx x.1)
  obtain ⟨v,cv⟩ := h.vc_count (h.df_sub fx y.1)
  have kl : k ≼ p ⊞ k := by rw [h.st_comm];exact h.st_grow _ _
  refine ⟨_,_,_,_,_,_,_,h.cc_weaken cap kl,cm,x,cu,y,cv,?_⟩
  have e := l _ _ _ _ _ _ _ _ (h.cc_weaken cap (h.st_grow p k)) cm x cu y cv
  unfold CBound at e ⊢
  rw [show r ⊠ (a ⊠ q) = r ⊠ q ⊠ a by ac_rfl,
    show r ⊠ (b ⊠ q) = r ⊠ q ⊠ b by ac_rfl]
  exact e


theorem cc_promote (ready : h.CReady) (sw : M.Sub W h.tape)
    (p : h.CChart F W L T) (hm : M.E m' M.N)
    (a' : a ≼ c ⊠ q) (b' : d ⊠ q ≼ b) (pq : Z ≺ q)
    (lo : M.App T (M.op m' (M.op c.val d.val)) x') :
    M.App T (M.op m' (M.op a.val b.val)) x' := by
  obtain ⟨D,e⟩ := h.cc_event W L m'
  obtain ⟨G,H,g,f,_,u⟩ := p _ hm c d D e
  obtain ⟨G',H',g',f',_,v⟩ := p _ hm a b D e
  obtain ⟨xw,w⟩ := (f _).mp ((u _).mp lo)
  refine (v _).mpr ((f' _).mpr ⟨xw,?_⟩)
  intro i hi
  obtain ⟨n,C,hn,l,t,cg⟩ := w _ hi
  obtain ⟨s,r⟩ := (g _).mp cg
  refine ⟨n,C,hn,l,t,(g' _).mpr ⟨s,?_⟩⟩
  intro X Y pieces
  have sx : M.Sub X h.tape := fun _ a => sw _ (s _ ((pieces.1 _).mp a).1)
  have sy : M.Sub Y h.tape := fun _ a => sw _ (s _ ((pieces.2 _).mp a).1)
  exact h.cc_mono ready sx sy ((h.cc_scaled ready sx sy pq).mpr (r _ _ pieces)) a' b'

theorem cc_demote (ready : h.CReady) (sw : M.Sub W h.tape)
    (p : h.CChart F W L T) (hm : M.E m' M.N)
    (a' : a ⊠ q ≼ c) (b' : d ≼ b ⊠ q) (pq : Z ≺ q)
    (lo : M.App T (M.op m' (M.op c.val d.val)) x') :
    M.App T (M.op m' (M.op a.val b.val)) x' := by
  obtain ⟨D,e⟩ := h.cc_event W L m'
  obtain ⟨G,H,g,f,_,u⟩ := p _ hm c d D e
  obtain ⟨G',H',g',f',_,v⟩ := p _ hm a b D e
  obtain ⟨xw,w⟩ := (f _).mp ((u _).mp lo)
  refine (v _).mpr ((f' _).mpr ⟨xw,?_⟩)
  intro i hi
  obtain ⟨n,C,hn,l,t,cg⟩ := w _ hi
  obtain ⟨s,r⟩ := (g _).mp cg
  refine ⟨n,C,hn,l,t,(g' _).mpr ⟨s,?_⟩⟩
  intro X Y pieces
  have sx : M.Sub X h.tape := fun _ a => sw _ (s _ ((pieces.1 _).mp a).1)
  have sy : M.Sub Y h.tape := fun _ a => sw _ (s _ ((pieces.2 _).mp a).1)
  exact (h.cc_scaled ready sx sy pq).mp (h.cc_mono ready sx sy (r _ _ pieces) a' b')

def CCoherent (R : V) :=
  ∀ m x, M.E m M.N → ∀ t q b d : BN M, Z ≺ q →
    M.App R (M.op (M.op m t.val) x) b.val →
    M.App R (M.op (M.op m (t ⊠ q).val) x) d.val →
    d ≼ b ⊠ q ∧ b ⊠ q ≼ d ⊞ q

theorem cc_coherent (ready : h.CReady) (sw : M.Sub W h.tape)
    (p : h.CChart F W L T) (s : h.CScore W T R) : h.CCoherent R := by
  intro m x hm t q b d pq u v
  obtain ⟨r,l⟩ := s.2 _ _ _ _ u
  obtain ⟨r',l'⟩ := s.2 _ _ _ _ v
  constructor
  · rcases h.st_lt_or (b ⊠ q) d with lt|lt
    · apply False.elim
      apply l' _ lt
      rcases r with y|⟨i,hi,e,a⟩
      · have y' : b = t := Subtype.ext y
        exact .inl (by rw [y'])
      let c : BN M := ⟨i,hi⟩
      have eq : t = b ⊞ c := Subtype.ext (h.st_val b c e)
      exact .inr ⟨_,(c ⊠ q).property,by rw [eq,h.vm_sum];exact h.st_trace _ _,
        h.cc_promote (q:=q) (c:=c) (d:=b) ready sw p hm
          (fun _ h => h) (fun _ h => h) pq a⟩
    exact lt
  rcases h.st_lt_or Z b with pos|z
  · obtain ⟨i,ie⟩ := h.st_diff (h.st_sle.mpr pos)
    rw [h.st_sadd,h.st_zadd] at ie
    subst b
    rw [h.vm_ss]
    apply (h.st_mono q).mpr
    rcases h.st_lt_or d (i ⊠ q) with di|di
    · have bt : S i ≼ t := by
        rcases r with y|⟨c,hc,e,_⟩
        · rw [show S i = t from Subtype.ext y];exact fun _ v => v
        rw [show t = S i ⊞ (⟨c,hc⟩ : BN M) from Subtype.ext (h.st_val _ _ e)]
        exact h.st_grow _ _
      obtain ⟨a,eq⟩ := h.st_diff (st_trans (h.st_le (h.st_lts.mpr (fun _ v => v))) bt)
      apply False.elim
      apply l _ h.ord_next
      have tq : t ⊠ q = i ⊠ q ⊞ a ⊠ q := by rw [← eq,h.vm_sum]
      rcases r' with y|⟨c,hc,e,z⟩
      · exact False.elim (h.st_not di (st_trans (h.st_grow _ _) (by rw [← tq,show d = t ⊠ q from Subtype.ext y];exact fun _ v => v)))
      let k : BN M := ⟨c,hc⟩
      have kt : t ⊠ q = d ⊞ k := Subtype.ext (h.st_val d k e)
      have le : a ⊠ q ≼ k := by
        apply (h.st_left (i ⊠ q)).mp
        rw [← tq,kt]
        exact (h.st_mono k).mpr (h.st_le di)
      exact .inr ⟨_,a.property,by rw [← eq]; exact h.st_trace _ _,
        h.cc_demote (c:=k) (d:=d) ready sw p hm le (h.st_le di) pq z⟩
    exact di
  rw [h.st_antisymm z (h.st_zle _),h.vm_zz]
  exact h.st_zle _


end
end IU872.ZF.Ops.Model
namespace IU872.ZF.ZFAD
universe u
open Ops.Model
variable {V : Type u} {E : V → V → Prop} (z : ZFAD E)

theorem conditional_common {W Y R S : V} (bound : z.model.CHorizon W Y R S)
    (k : BN z.ops) : ∃ m : BN z.ops, ∃ O,
      z.model.PrefixCap k.val z.model.tape O ∧
      ∀ x, E x z.model.tape → ¬ E x O → z.model.CFrequent R S x m := by
  obtain ⟨m,a⟩ := bound (z.model.bs k)
  obtain ⟨F,up,t⟩ := z.model.cc_bad_table R S m
  obtain ⟨O,c,w⟩ := z.cc_continuity k.property up
    (fun i hi => z.model.cc_individual a t ⟨i,hi⟩)
  exact ⟨m,O,c,fun x hx no i => (t i x hx).mp (w _ hx no _ i.property)⟩

end IU872.ZF.ZFAD
