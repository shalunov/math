import CondQuota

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

def cthree := S (S (S Z))

def CTrim (M : Ops V) (three a b e : V) :=
  ∃ w, M.E w M.N ∧ (M.AddTrace a w b ∨ M.AddTrace b w a) ∧
    ((M.Sub w three ∧ e = M.zero) ∨ M.AddTrace three e w)

theorem cc_trim (a b : BN M) : ∃ e : BN M, CTrim M h.cthree.val a.val b.val e.val := by
  obtain ⟨w,d⟩ := h.vg_exists a b
  have t : M.AddTrace a.val w.val b.val ∨ M.AddTrace b.val w.val a.val := by
    rcases d with rfl|rfl
    · exact .inl (h.st_trace _ _)
    exact .inr (h.st_trace _ _)
  rcases h.st_lt_or h.cthree w with v|v
  · obtain ⟨e,rfl⟩ := h.st_diff (h.st_le v)
    exact ⟨e,_,(h.cthree ⊞ e).property,t,.inr (h.st_trace _ _)⟩
  exact ⟨Z,_,w.property,t,.inl ⟨v,rfl⟩⟩

theorem cc_gap_one (l : h.CClose t a s u) (r : h.CClose t b s v)
    (d : a ⊞ w = b) (g' : h.VGap u v g) : w ⊠ s ≼ h.cthree ⊠ s ⊞ t ⊠ g := by
  have vv : v ≼ u ⊞ g := by
    rcases g' with rfl|rfl
    · exact fun _ e => e
    exact st_trans (h.st_grow v g) (h.st_grow _ _)
  have lt := h.vm_mono t vv
  rw [h.vm_comm v,h.vm_comm (u ⊞ g),h.vm_dis] at lt
  have w' := st_trans r.2 ((h.st_mono _).mpr (st_trans lt ((h.st_mono _).mpr l.1)))
  rw [← d,h.vm_sum] at w'
  apply (h.st_left (a ⊠ s)).mp
  refine st_trans w' ?_
  have eq : h.cthree ⊠ s = s ⊞ s ⊞ s := by
    unfold cthree
    rw [h.vm_ss,h.vm_ss,h.vm_ss,h.vm_zz,h.st_zadd]
  rw [eq,show a ⊠ s ⊞ s ⊞ t ⊠ g ⊞ (s ⊞ s) = a ⊠ s ⊞ (s ⊞ s ⊞ s ⊞ t ⊠ g) by ac_rfl]
  exact fun _ e => e

theorem cc_debit (l : h.CClose t a s u) (r : h.CClose t b s v)
    (d : CTrim M h.cthree.val a.val b.val e.val) (g' : h.VGap u v g) :
    e ⊠ e ⊠ (s ⊠ s) ≼ g ⊠ g ⊠ (t ⊠ t) := by
  obtain ⟨w,hw,eq,d⟩ := d
  let i : BN M := ⟨w,hw⟩
  have le : i ⊠ s ≼ h.cthree ⊠ s ⊞ t ⊠ g := by
    rcases eq with q|q
    · exact h.cc_gap_one l r (Subtype.ext (h.st_val a i q).symm) g'
    exact h.cc_gap_one r l (Subtype.ext (h.st_val b i q).symm) (Or.symm g')
  have es : e ⊠ s ≼ t ⊠ g := by
    rcases d with ⟨_,eq⟩|tr
    · have eq' : e = Z := Subtype.ext eq
      rw [eq',h.vm_zz]
      exact h.st_zle _
    have eq' : i = h.cthree ⊞ e := Subtype.ext (h.st_val h.cthree e tr)
    rw [eq',h.vm_sum] at le
    exact (h.st_left _).mp le
  rw [show e ⊠ e ⊠ (s ⊠ s) = e ⊠ s ⊠ (e ⊠ s) by ac_rfl,
    show g ⊠ g ⊠ (t ⊠ t) = t ⊠ g ⊠ (t ⊠ g) by ac_rfl]
  refine st_trans (h.vm_mono (e ⊠ s) es) ?_
  rw [h.vm_comm (t ⊠ g) (e ⊠ s)]
  exact h.vm_mono _ es

def CCredit (s t b e : BN M) :=
  b ⊠ (s ⊠ s) ⊞ e ⊠ (t ⊠ t) ≼ t ⊠ t ⊠ (s ⊠ s)

theorem cc_pay (c : h.CCredit s t b e) (p : g ⊠ g ⊞ v = e)
    (d : u ⊠ u ⊠ (s ⊠ s) ≼ g ⊠ g ⊠ (t ⊠ t)) :
    h.CCredit s t (b ⊞ u ⊠ u) v := by
  subst e
  unfold CCredit at *
  rw [h.vm_sum (g ⊠ g),← h.st_assoc] at c
  rw [h.vm_sum]
  exact st_trans ((h.st_mono _).mpr ((h.st_left _).mpr d)) c


def CLog (R D x m t j G : V) :=
  M.IsFun G (M.succ j) M.N ∧ M.App G m M.zero ∧
    ∀ i, M.E i j → M.Sub m i → ∃ u v a b g q,
      M.App G i u ∧ M.App G (M.succ i) v ∧
      M.App R (M.op (M.op i t) x) a ∧ M.App D (M.op (M.op i t) x) b ∧
      M.E g M.N ∧ CTrim M h.cthree.val a b g ∧ M.MulTrace g g q ∧ M.AddTrace u q v

theorem cc_log_zero (R D x m t : V) : ∃ G, h.CLog R D x m t m G ∧ M.App G m M.zero := by
  obtain ⟨G,f,g⟩ := h.const_fun (M.succ m) h.ind.1
  have a := g _ h.ord_next
  exact ⟨G,⟨f,a,fun i e s => (h.nonmem_self (s i e)).elim⟩,a⟩

theorem cc_log_step (w : h.CLog R D x' m' t.val j.val G) (endv : M.App G j.val v.val)
    (u : M.App R (M.op (M.op j.val t.val) x') a.val)
    (q : M.App D (M.op (M.op j.val t.val) x') b.val)
    (tr : CTrim M h.cthree.val a.val b.val g.val) :
    ∃ G', h.CLog R D x' m' t.val (S j).val G' ∧ M.App G' (S j).val (v ⊞ g ⊠ g).val := by
  obtain ⟨G',f,e,l⟩ := h.extend_trace w.1 (v ⊞ g ⊠ g).property
  refine ⟨G',⟨f,l _ _ w.2.1,?_⟩,e⟩
  intro i hi s
  rcases h.succ.mp hi with y|y
  · obtain ⟨u,v,a,b,g,t,gu,gv,p,j,hg,r,b',t'⟩ := w.2.2 i y s
    exact ⟨u,v,a,b,g,t,l _ _ gu,l _ _ gv,p,j,hg,r,b',t'⟩
  subst i
  exact ⟨_,_,_,_,_,_,l _ _ endv,e,u,q,g.property,tr,h.vm_trace _ _,h.st_trace _ _⟩

def CAccount (R D x m : V) (t s j e : BN M) :=
  ∃ G, ∃ v : BN M, h.CLog R D x m t.val j.val G ∧ M.App G j.val v.val ∧ h.CCredit s t v e

theorem cc_credit_graph (s t : BN M) :
    ∃ H, ∀ b e : BN M, M.App H b.val e.val ↔ h.CCredit s t b e := by
  obtain ⟨S',a⟩ := h.cc_sum_graph
  obtain ⟨P,m⟩ := h.cc_mul_graph
  obtain ⟨H,_,eq⟩ := h.graph M.N M.N (fun b e => ∃ u v w, M.App P (M.op b (s ⊠ s).val) u ∧
    M.App P (M.op e (t ⊠ t).val) v ∧ M.App S' (M.op u v) w ∧ M.Sub w (t ⊠ t ⊠ (s ⊠ s)).val)
    (by unfold Sub;zf_form)
  refine ⟨H,?_⟩
  intro b e
  rw [eq]
  constructor
  · rintro ⟨_,_,u,v,w,r,q,y,le⟩
    rw [(m _ _ _).mp r,(m _ _ _).mp q] at y
    rw [(a _ _ _).mp y] at le
    exact le
  exact fun le => ⟨b.property,e.property,_,_,_,(m _ _ _).mpr rfl,(m _ _ _).mpr rfl,(a _ _ _).mpr rfl,le⟩

theorem cc_account_graph (R D x m : V) (t s : BN M) :
    ∃ H, ∀ j e : BN M, M.App H j.val e.val ↔ h.CAccount R D x m t s j e := by
  obtain ⟨T,a⟩ := h.cc_credit_graph s t
  obtain ⟨H,_,eq⟩ := h.graph M.N M.N (fun j e => ∃ G v,
    M.E v M.N ∧ h.CLog R D x m t.val j G ∧ M.App G j v ∧ M.App T v e)
    (by unfold CLog CTrim IsFun MulTrace AddTrace Sub;zf_form)
  refine ⟨H,?_⟩
  intro j e
  rw [eq]
  constructor
  · rintro ⟨_,_,G,v,hv,l,w,r⟩
    exact ⟨G,⟨v,hv⟩,l,w,(a ⟨v,hv⟩ e).mp r⟩
  rintro ⟨G,v,l,w,r⟩
  exact ⟨j.property,e.property,G,_,v.property,l,w,(a v e).mpr r⟩

end
end IU872.ZF.Ops.Model
