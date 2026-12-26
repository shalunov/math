import CondCover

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

def CPieces (M : Ops V) (D C X Y : V) :=
  (∀ z, M.E z X ↔ M.E z C ∧ M.E z D) ∧ (∀ z, M.E z Y ↔ M.E z C ∧ ¬ M.E z D)

def CSign (D C : V) (a b : BN M) :=
  ∀ X Y, CPieces M D C X Y → h.CLe a X b Y

theorem cc_pieces (D C : V) : ∃ X Y, CPieces M D C X Y := by
  obtain ⟨X,x⟩ := h.sep C (fun z => M.E z D) (by zf_form)
  obtain ⟨Y,y⟩ := h.sep C (fun z => ¬ M.E z D) (by zf_form)
  exact ⟨X,Y,x,y⟩

theorem cc_sign_iff (p : CPieces M D C X Y) :
    h.CSign D C a b ↔ h.CLe a X b Y := by
  refine ⟨fun c => c _ _ p,?_⟩
  intro l U T u
  rw [show U = X from h.ext fun _ => (u.1 _).trans (p.1 _).symm,
    show T = Y from h.ext fun _ => (u.2 _).trans (p.2 _).symm]
  exact l

theorem cc_sign_table (W D : V) (sw : M.Sub W h.tape) (a b : BN M) :
    ∃ G, ∀ C, M.E C G ↔ M.Sub C W ∧ h.CSign D C a b := by
  obtain ⟨T,t⟩ := h.cc_table a b
  obtain ⟨G,g⟩ := h.sep (M.pow W)
    (fun C => ∀ X Y, CPieces M D C X Y → M.App T X Y) (by unfold CPieces;zf_form)
  refine ⟨G,?_⟩
  intro C
  rw [g,h.pow]
  have e (s : M.Sub C W) (X Y) (p : CPieces M D C X Y) : M.App T X Y ↔ h.CLe a X b Y :=
    t X Y (fun _ u => sw _ (s _ ((p.1 _).mp u).1)) (fun _ u => sw _ (s _ ((p.2 _).mp u).1))
  exact ⟨fun v => ⟨v.1,fun X Y p => (e v.1 X Y p).mp (v.2 _ _ p)⟩,
    fun v => ⟨v.1,fun X Y p => (e v.1 X Y p).mpr (v.2 _ _ p)⟩⟩

omit h in
theorem cc_parts {P : V → Prop} (p : VPart M C A B)
    (r : ∀ z, M.E z X ↔ M.E z A ∧ P z) (s : ∀ z, M.E z Y ↔ M.E z B ∧ P z)
    (t : ∀ z, M.E z U ↔ M.E z C ∧ P z) : VPart M U X Y := by
  constructor
  · intro z
    rw [t,r,s,p.1]
    exact ⟨fun ⟨e,f⟩ => e.elim (fun x => .inl ⟨x,f⟩) (fun y => .inr ⟨y,f⟩),
      fun e => e.elim (fun x => ⟨.inl x.1,x.2⟩) (fun y => ⟨.inr y.1,y.2⟩)⟩
  exact fun _ x y => p.2 _ ((r _).mp x).1 ((s _).mp y).1

theorem cc_class (ready : h.CReady) (sw : M.Sub W h.tape)
    (g : ∀ C, M.E C G ↔ M.Sub C W ∧ h.CSign D C a b) : h.CClass W G := by
  refine ⟨fun _ v => ((g _).mp v).1,(g _).mpr ⟨fun _ v => (h.empty v).elim,?_⟩,?_,?_⟩
  · exact (h.cc_sign_iff (X:=M.zero) (Y:=M.zero) ⟨fun _ =>
      ⟨fun e => (h.empty e).elim,And.left⟩,fun _ => ⟨fun e => (h.empty e).elim,And.left⟩⟩).mpr
      (h.cc_nil a b)
  · intro C A B p x y
    obtain ⟨sa,ga⟩ := (g _).mp x
    obtain ⟨sb,gb⟩ := (g _).mp y
    have sc : M.Sub C W := fun _ v => ((p.1 _).mp v).elim (sa _) (sb _)
    refine (g _).mpr ⟨sc,?_⟩
    intro U T c
    obtain ⟨X,Y,i⟩ := h.cc_pieces D A
    obtain ⟨P,Q,j⟩ := h.cc_pieces D B
    exact h.cc_add ready (fun _ u => sw _ (sc _ ((c.1 _).mp u).1))
      (fun _ u => sw _ (sc _ ((c.2 _).mp u).1)) (cc_parts p i.1 j.1 c.1)
      (cc_parts p i.2 j.2 c.2) (ga _ _ i) (gb _ _ j)
  intro C sc ap
  refine (g _).mpr ⟨sc,?_⟩
  intro X Y p
  apply h.cc_limit ready
  intro k
  obtain ⟨O,U,cap,gu,r⟩ := ap k
  obtain ⟨su,v⟩ := (g _).mp gu
  obtain ⟨P,Q,q⟩ := h.cc_pieces D U
  refine ⟨O,P,Q,cap,fun _ e => sw _ (su _ ((q.1 _).mp e).1),
    fun _ e => sw _ (su _ ((q.2 _).mp e).1),v _ _ q,?_⟩
  intro x hx no
  rw [p.1,p.2,q.1,q.2,r x hx no]
  exact ⟨Iff.rfl,Iff.rfl⟩


theorem cc_other (ready : h.CReady) (f : h.TapeLusin W F)
    (g : ∀ C, M.E C G ↔ M.Sub C W ∧ h.CSign D C a b)
    (r : ∀ C, M.E C R ↔ M.Sub C W ∧ h.CSign B C b a)
    (comp : ∀ x, M.E x B ↔ M.E x W ∧ ¬ M.E x D)
    (neg : ¬ CFreq M F W m' G x') : CFreq M F W m' R x' := by
  intro i hi
  apply Classical.byContradiction
  intro miss
  apply neg
  intro j hj
  obtain ⟨n,hn,ik,jk⟩ := h.take_max hi hj
  obtain ⟨C,c⟩ := h.cc_cell F W m' n x'
  have sw : M.Sub C W := fun _ e => ((c _).mp e).1
  obtain ⟨X,Y,p⟩ := h.cc_pieces D C
  have q : CPieces M B C Y X := by
    constructor
    · intro z
      rw [p.2,comp]
      exact ⟨fun v => ⟨v.1,sw _ v.1,v.2⟩,fun v => ⟨v.1,v.2.2⟩⟩
    intro z
    rw [p.1,comp]
    exact ⟨fun v => ⟨v.1,fun w => w.2 v.2⟩,fun v =>
      ⟨v.1,Classical.byContradiction fun e => v.2 ⟨sw _ v.1,e⟩⟩⟩
  rcases h.cc_total ready (A:=X) (B:=Y) (fun _ v => f.sub _ (sw _ ((p.1 _).mp v).1))
      (fun _ v => f.sub _ (sw _ ((p.2 _).mp v).1)) a b with l|l
  · exact ⟨n,C,hn,jk,c,(g _).mpr ⟨sw,(h.cc_sign_iff p).mpr l⟩⟩
  exact (miss ⟨n,C,hn,ik,c,(r _).mpr ⟨sw,(h.cc_sign_iff q).mpr l⟩⟩).elim


def CThreshold (F W m D : V) (a b : BN M) (H : V) :=
  CMeas M F W m H ∧
    ∀ A X Y, CMeas M F W m A → CPieces M D A X Y →
      (M.Sub A H → h.CLe a X b Y) ∧ ((∀ x, M.E x A → ¬ M.E x H) → h.CLe b Y a X)

theorem cc_calibrate (ready : h.CReady) (f : h.TapeLusin W F) (hm : M.E m' M.N)
    (g : ∀ C, M.E C G ↔ M.Sub C W ∧ h.CSign D C a b)
    (meas : CMeas M F W m' H)
    (e : ∀ x, M.E x H ↔ M.E x W ∧ CFreq M F W m' G x) : h.CThreshold F W m' D a b H := by
  obtain ⟨B,c⟩ := h.sep W (fun x => ¬ M.E x D) (by zf_form)
  obtain ⟨R,r⟩ := h.cc_sign_table W B f.sub b a
  refine ⟨meas,?_⟩
  intro A X Y ma p
  constructor
  · intro sub
    have ag := h.cc_full ready (h.cc_class ready f.sub g) f hm ma
      (fun x ax => ((e _).mp (sub x ax)).2)
    exact ((g _).mp ag).2 _ _ p
  intro disj
  have ar := h.cc_full ready (h.cc_class ready f.sub r) f hm ma
    (fun x ax => h.cc_other ready f g r c (fun v => disj x ax ((e _).mpr ⟨ma.1 _ ax,v⟩)))
  apply ((r _).mp ar).2
  constructor
  · intro z
    rw [p.2,c]
    exact ⟨fun v => ⟨v.1,ma.1 _ v.1,v.2⟩,fun v => ⟨v.1,v.2.2⟩⟩
  intro z
  rw [p.1,c]
  exact ⟨fun v => ⟨v.1,fun w => w.2 v.2⟩,fun v =>
      ⟨v.1,Classical.byContradiction fun e => v.2 ⟨ma.1 _ v.1,e⟩⟩⟩

theorem cc_threshold (ready : h.CReady) (f : h.TapeLusin W F) (hm : M.E m' M.N)
    (D : V) (a b : BN M) :
    ∃ G H, (∀ C, M.E C G ↔ M.Sub C W ∧ h.CSign D C a b) ∧
      (∀ x, M.E x H ↔ M.E x W ∧ CFreq M F W m' G x) ∧ h.CThreshold F W m' D a b H := by
  obtain ⟨G,g⟩ := h.cc_sign_table W D f.sub a b
  obtain ⟨H,meas,e⟩ := h.cc_freq_meas f.ff m' G
  exact ⟨G,H,g,e,h.cc_calibrate ready f hm g meas e⟩

end
end IU872.ZF.Ops.Model
