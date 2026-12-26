import CondPool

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

variable {P' Q' B' D' : V}

def cdozen := h.vdub (h.vsix (S Z))

theorem cc_dozen (b : BN M) : h.cdozen ⊠ b = h.vdub (h.vsix b) := by
  unfold cdozen vdub vsix vfour
  simp only [h.vm_sum,h.vm_ss,h.vm_zz,h.st_zadd]

theorem cc_bill (pt : Z ≺ t)
    (le : r ⊠ (t ⊠ t) ≼ h.vdub (h.vsix (b ⊠ t ⊠ t) ⊞ h.vsix (c ⊠ t ⊠ t))) :
    r ≼ h.cdozen ⊠ b ⊞ h.cdozen ⊠ c := by
  apply h.vm_cancel (h.vm_pos pt pt)
  rw [h.vm_sum,h.vm_assoc,h.vm_assoc,h.cc_dozen,h.cc_dozen,← h.vd_dist,
    ← h.vm_assoc b,← h.vm_assoc c]
  exact le

def CStop (M : Ops V) (B D Q K k e i p : V) :=
  ∃ U W, M.App B i U ∧ M.App D i W ∧ M.E p U ∧ ¬ M.E p Q ∧ ¬ VLive M K k U W e p

theorem cc_rejected (f : h.CField I P O n B) (Q : V) :
    ∃ A, (∀ i p, M.App A i p ↔ ∃ U, M.App B i U ∧ M.E p U ∧ M.E p Q) ∧
      CUniq M A ∧ ∀ i p, M.App A i p → M.E p (h.space n.val M.two) := by
  obtain ⟨A,_,e⟩ := h.graph I (h.space n.val M.two)
    (fun i p => ∃ U, M.App B i U ∧ M.E p U ∧ M.E p Q) (by zf_form)
  refine ⟨A,?_,?_,fun _ _ u => ((e _ _).mp u).2.1⟩
  · intro i p
    rw [e]
    refine ⟨fun v => v.2.2,?_⟩
    rintro ⟨U,u,a,b⟩
    obtain ⟨i',x⟩ := h.app_mem f.func u
    exact ⟨i',h.pow.mp x _ a,U,u,a,b⟩
  intro i j p r s
  obtain ⟨_,_,_,u,x,_⟩ := (e _ _).mp r
  obtain ⟨_,_,_,w,y,_⟩ := (e _ _).mp s
  exact f.disjoint _ _ _ _ _ u w x y

theorem cc_stops (f : h.CField I P O n B) (D Q K k e : V) :
    ∃ A, (∀ i p, M.App A i p ↔ CStop M B D Q K k e i p) ∧
      CUniq M A ∧ ∀ i p, M.App A i p → M.E p (h.space n.val M.two) := by
  obtain ⟨A,_,eq⟩ := h.graph I (h.space n.val M.two) (CStop M B D Q K k e)
    (by unfold CStop VLive;zf_form)
  refine ⟨A,?_,?_,fun _ _ u => ((eq _ _).mp u).2.1⟩
  · intro i p
    rw [eq]
    refine ⟨fun v => v.2.2,?_⟩
    intro g
    have m : M.E i I ∧ M.E p (h.space n.val M.two) := by
      obtain ⟨_,_,u,_,a,_⟩ := g
      obtain ⟨i',x⟩ := h.app_mem f.func u
      exact ⟨i',h.pow.mp x _ a⟩
    exact ⟨m.1,m.2,g⟩
  intro i j p r s
  obtain ⟨_,_,_,_,u,_,x,_⟩ := (eq _ _).mp r
  obtain ⟨_,_,_,_,w,_,y,_⟩ := (eq _ _).mp s
  exact f.disjoint _ _ _ _ _ u w x y

def CMax (B D I Q K : V) (t q : BN M) :=
  ∀ k : BN M, ∃ X, ∃ r : BN M,
    (∀ p, M.E p X ↔ ∃ i, M.E i I ∧ CStop M B D Q K k.val (t ⊠ t).val i p) ∧
    VC M X r.val ∧ r ≼ (h.cdozen ⊞ h.cdozen) ⊠ q

theorem cc_aggregate (f : h.CField I P O n B) (g : h.CField I P' O n D)
    (fi : h.DFin I) (cq : VC M Q q.val) (pt : Z ≺ t)
    (co : ∀ i U W, M.App B i U → M.App D i W → VSame M Q U W)
    (maximal : h.VMaximal (h.space n.val M.two) Q H t T) :
    ∃ L K, VQuotes M (h.space n.val M.two) T t.val L ∧
      VPaths M (h.space n.val M.two) L H K ∧
      (∀ i A D e x, VLive M K (M.succ i) A D e x → VTransit M L H K i A D e x) ∧
      (∀ A D (e : BN M) x, VLive M K M.zero A D e.val x → Z ≺ e) ∧ h.CMax B D I Q K t q := by
  obtain ⟨L,K,l,w,v,z,bd⟩ := maximal
  refine ⟨L,K,l,w,v,z,?_⟩
  intro k
  obtain ⟨A,ea,ua,ta⟩ := h.cc_stops f D Q K k.val (t ⊠ t).val
  obtain ⟨B',eb,ub,tb⟩ := h.cc_rejected f Q
  obtain ⟨D',ed,ud,td⟩ := h.cc_rejected g Q
  have fx := h.df_space (h.df_nat n.property)
  have small {i U W} (ui : M.App B i U) (wi : M.App D i W) :
      ∃ X Y Z', ∃ r b c : BN M,
        (∀ z, M.E z X ↔ M.App A i z) ∧ (∀ z, M.E z Y ↔ M.App B' i z) ∧
        (∀ z, M.E z Z' ↔ M.App D' i z) ∧ VC M X r.val ∧ VC M Y b.val ∧ VC M Z' c.val ∧
        r ≼ h.cdozen ⊠ b ⊞ h.cdozen ⊠ c := by
    have su := h.pow.mp (h.app_mem f.func ui).2
    have sw := h.pow.mp (h.app_mem g.func wi).2
    obtain ⟨a,u,b,cu⟩ := h.vcut_ex (h.df_sub fx su) Q
    obtain ⟨d,y,c,cw⟩ := h.vcut_ex (h.df_sub fx sw) Q
    have eq := co i U W ui wi
    obtain rfl := h.vd_same cu cw eq
    obtain ⟨X,r,x,cr,le⟩ := bd U W k a d u b c _ su sw eq cu cw (fun _ v => v)
    obtain ⟨_,_,Y,_,ey,_,cy⟩ := cu
    obtain ⟨_,_,Z',_,ez,_,cz⟩ := cw
    refine ⟨X,Y,Z',r,b,c,?_,?_,?_,cr,cy,cz,h.cc_bill pt le⟩
    · intro p
      rw [x,ea]
      refine ⟨fun u => ⟨U,W,ui,wi,u⟩,?_⟩
      rintro ⟨_,_,a,b,s⟩
      obtain rfl := h.app_unique f.func ui a
      obtain rfl := h.app_unique g.func wi b
      exact s
    · intro p
      rw [ey,eb]
      refine ⟨fun u => ⟨U,ui,u⟩,?_⟩
      rintro ⟨_,a,s⟩
      obtain rfl := h.app_unique f.func ui a
      exact s
    intro p
    rw [ez,ed]
    refine ⟨fun u => ⟨W,wi,u⟩,?_⟩
    rintro ⟨_,a,s⟩
    obtain rfl := h.app_unique g.func wi a
    exact s
  obtain ⟨X,Y,U,r,b,c,x,y,u,cr,cy,cu,le⟩ :=
    h.cc_pool_bound (t:=h.cdozen) fi fx ta tb td ua ub ud (by
      intro i hi
      obtain ⟨_,_,a,_⟩ := f.func.2 _ hi
      obtain ⟨_,_,d,_⟩ := g.func.2 _ hi
      exact small a d)
  have by' := h.vc_le cy cq (by
    intro p hp
    obtain ⟨i,_,e⟩ := (y _).mp hp
    obtain ⟨_,_,_,t⟩ := (eb _ _).mp e
    exact t)
  have bu := h.vc_le cu cq (by
    intro p hp
    obtain ⟨i,_,e⟩ := (u _).mp hp
    obtain ⟨_,_,_,t⟩ := (ed _ _).mp e
    exact t)
  refine ⟨X,r,?_,cr,st_trans le ?_⟩
  · intro p
    rw [x]
    exact ⟨fun ⟨i,hi,v⟩ => ⟨i,hi,(ea _ _).mp v⟩,fun ⟨i,hi,v⟩ => ⟨i,hi,(ea _ _).mpr v⟩⟩
  rw [h.vm_sum,h.vm_comm _ b,h.vm_comm _ c,h.vm_comm _ q]
  exact h.st_add_le (h.vm_mono _ by') (h.vm_mono _ bu)

end
end IU872.ZF.Ops.Model
