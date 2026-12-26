import CondFit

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

variable {Z₁ Z₂ Z₃ : V}

def CBag (M : Ops V) (I A X : V) := ∀ x, M.E x X ↔ ∃ i, M.E i I ∧ M.App A i x

def CUniq (M : Ops V) (A : V) := ∀ i j x, M.App A i x → M.App A j x → i = j

theorem cc_bag {Z' : V} (sa : ∀ i x, M.App A i x → M.E x Z') (I : V) :
    ∃ X, CBag M I A X := by
  obtain ⟨X,e⟩ := h.sep Z' (fun x => ∃ i, M.E i I ∧ M.App A i x) (by zf_form)
  exact ⟨X,fun _ => (e _).trans ⟨And.right,fun v => by
    obtain ⟨i,hi,p⟩ := v
    exact ⟨sa _ _ p,i,hi,p⟩⟩⟩

theorem cc_bag_add (fx : h.DFin Z₁) (sa : ∀ i x, M.App A i x → M.E x Z₁)
    (ua : CUniq M A) (add : h.DAdd I i' J) (ne : ¬ M.E i' I)
    (x : CBag M I A X) (y : CBag M J A Y) (p : ∀ z, M.E z P ↔ M.App A i' z)
    (cx : VC M X u.val) (cp : VC M P v.val) : VC M Y (u ⊞ v).val := by
  have sx : M.Sub X Z₁ := by
    intro z hz
    obtain ⟨_,_,t⟩ := (x _).mp hz
    exact sa _ _ t
  apply h.vc_union (h.df_sub fx sx) _ cx cp
  constructor
  · intro z
    rw [x,y,p]
    constructor
    · rintro ⟨i,hi,b⟩
      rcases (add _).mp hi with u|rfl
      · exact .inl ⟨i,u,b⟩
      exact .inr b
    rintro (⟨i,hi,b⟩|b)
    · exact ⟨i,(add _).mpr (.inl hi),b⟩
    exact ⟨i',(add _).mpr (.inr rfl),b⟩
  intro z xz pz
  obtain ⟨j,hj,b⟩ := (x _).mp xz
  exact ne (ua _ _ _ b ((p _).mp pz) ▸ hj)

theorem cc_pool_bound (fi : h.DFin I) (fz : h.DFin Z₁)
    (ta : ∀ i x, M.App A i x → M.E x Z₁) (tb : ∀ i x, M.App B i x → M.E x Z₁)
    (tc : ∀ i x, M.App C i x → M.E x Z₁) (ua : CUniq M A) (ub : CUniq M B) (uc : CUniq M C)
    (localbd : ∀ i, M.E i I → ∃ P Q R, ∃ a b c : BN M,
      (∀ z, M.E z P ↔ M.App A i z) ∧ (∀ z, M.E z Q ↔ M.App B i z) ∧
      (∀ z, M.E z R ↔ M.App C i z) ∧ VC M P a.val ∧ VC M Q b.val ∧ VC M R c.val ∧
      a ≼ t ⊠ b ⊞ t ⊠ c) :
    ∃ X Y U, ∃ a b c : BN M, CBag M I A X ∧ CBag M I B Y ∧ CBag M I C U ∧
      VC M X a.val ∧ VC M Y b.val ∧ VC M U c.val ∧ a ≼ t ⊠ b ⊞ t ⊠ c := by
  obtain ⟨L,l⟩ := h.cc_mul_graph
  obtain ⟨H,e⟩ := h.cc_sum_graph
  let good := fun J => ∃ X Y U a b c, CBag M J A X ∧ CBag M J B Y ∧ CBag M J C U ∧
    VC M X a ∧ VC M Y b ∧ VC M U c ∧
    ∃ i j k, M.App L (M.op t.val b) i ∧ M.App L (M.op t.val c) j ∧
      M.App H (M.op i j) k ∧ M.Sub a k
  have get {J} (g : good J) :
      ∃ X Y U, ∃ a b c : BN M, CBag M J A X ∧ CBag M J B Y ∧ CBag M J C U ∧
        VC M X a.val ∧ VC M Y b.val ∧ VC M U c.val ∧ a ≼ t ⊠ b ⊞ t ⊠ c := by
    obtain ⟨X,Y,U,a,b,c,x,y,u,ca,cb,cc,i,j,k,w,q,m,r⟩ := g
    rw [(l t ⟨b,cb.1⟩ i).mp w,(l t ⟨c,cc.1⟩ j).mp q] at m
    rw [(e _ _ _).mp m] at r
    exact ⟨X,Y,U,⟨a,ca.1⟩,⟨b,cb.1⟩,⟨c,cc.1⟩,x,y,u,ca,cb,cc,r⟩
  have put {J X Y U} {a b c : BN M} (x : CBag M J A X) (y : CBag M J B Y) (u : CBag M J C U)
      (ca : VC M X a.val) (cb : VC M Y b.val) (cc : VC M U c.val)
      (le : a ≼ t ⊠ b ⊞ t ⊠ c) : good J :=
    ⟨X,Y,U,_,_,_,x,y,u,ca,cb,cc,_,_,_,(l t b _).mpr rfl,(l t c _).mpr rfl,(e _ _ _).mpr rfl,le⟩
  suffices g : M.Sub I I → good I from get (g (fun _ v => v))
  have zero (A) : CBag M M.zero A M.zero := fun _ => ⟨fun v => (h.empty v).elim,
    fun ⟨_,u,_⟩ => (h.empty u).elim⟩
  refine h.df_ind fi (fun J => M.Sub J I → good J)
    (by unfold good CBag VC Lists Injects IsFun Sub;zf_form)
    (fun _ => put (zero _) (zero _) (zero _) h.cc_zero h.cc_zero h.cc_zero (h.st_zle _)) ?_
  intro K i J ih ne add sub
  obtain ⟨X,Y,U,a,b,c,x,y,u,ca,cb,cc,r⟩ := get (ih (fun _ v => sub _ ((add _).mpr (.inl v))))
  obtain ⟨P,Q,R,d,f,g,p,q,w,cd,cf,cg,s⟩ := localbd i (sub _ ((add _).mpr (.inr rfl)))
  obtain ⟨X',x'⟩ := h.cc_bag ta J
  obtain ⟨Y',y'⟩ := h.cc_bag tb J
  obtain ⟨U',u'⟩ := h.cc_bag tc J
  refine put x' y' u' (h.cc_bag_add fz ta ua add ne x x' p ca cd)
    (h.cc_bag_add fz tb ub add ne y y' q cb cf) (h.cc_bag_add fz tc uc add ne u u' w cc cg) ?_
  rw [h.vm_dis,h.vm_dis,h.st_swap]
  exact h.st_add_le r s

end
end IU872.ZF.Ops.Model
