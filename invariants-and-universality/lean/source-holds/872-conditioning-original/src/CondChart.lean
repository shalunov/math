import CondGraph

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

def CEvent (M : Ops V) (W L m D : V) := ∀ x, M.E x D ↔ M.E x W ∧ M.App L m x

theorem cc_event (W L m : V) : ∃ D, CEvent M W L m D :=
  h.sep W (fun x => M.App L m x) (by zf_form)

def CSigns (W L T : V) := ∀ m, M.E m M.N → ∀ a b : BN M, ∀ D, CEvent M W L m D →
  ∀ C, M.App T (M.op m (M.op a.val b.val)) C ↔ M.Sub C W ∧ h.CSign D C a b

theorem cc_signs (sw : M.Sub W h.tape) (L : V) : ∃ T, h.CSigns W L T := by
  obtain ⟨Q,e⟩ := h.cc_all_graph
  let P := fun z C => ∃ m r D, z = M.op m r ∧ CEvent M W L m D ∧
    ∀ X Y, CPieces M D C X Y → M.App Q r (M.op X Y)
  obtain ⟨T,_,t⟩ := h.graph (h.prod M.N (h.prod M.N M.N)) (M.pow W) P
    (by unfold P CEvent CPieces;zf_form)
  refine ⟨T,?_⟩
  intro m hm a b D d C
  rw [t,h.op_mem,h.op_mem,h.pow]
  have q (s : M.Sub C W) (X Y) (p : CPieces M D C X Y) :=
    e a b X Y (fun _ x => sw _ (s _ ((p.1 _).mp x).1))
      (fun _ y => sw _ (s _ ((p.2 _).mp y).1))
  constructor
  · rintro ⟨_,s,n,r,A,eq,u,v⟩
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp eq
    have da : D = A := h.ext fun _ => (d _).trans (u _).symm
    subst A
    exact ⟨s,fun _ _ p => (q s _ _ p).mp (v _ _ p)⟩
  rintro ⟨s,v⟩
  exact ⟨⟨hm,a.property,b.property⟩,s,_,_,D,rfl,d,
    fun _ _ p => (q s _ _ p).mpr (v _ _ p)⟩

def CChart (F W L T : V) := ∀ m, M.E m M.N → ∀ a b : BN M, ∀ D, CEvent M W L m D →
  ∃ G H, (∀ C, M.E C G ↔ M.Sub C W ∧ h.CSign D C a b) ∧
    (∀ x, M.E x H ↔ M.E x W ∧ CFreq M F W m G x) ∧ h.CThreshold F W m D a b H ∧
    ∀ x, M.App T (M.op m (M.op a.val b.val)) x ↔ M.E x H

theorem cc_chart (ready : h.CReady) (f : h.TapeLusin W F) (L : V) : ∃ T, h.CChart F W L T := by
  obtain ⟨Q,q⟩ := h.cc_signs f.sub L
  let P := fun z x => ∃ m r G, z = M.op m r ∧ (∀ C, M.E C G ↔ M.App Q z C) ∧ CFreq M F W m G x
  obtain ⟨T,_,t⟩ := h.graph (h.prod M.N (h.prod M.N M.N)) W P
    (by unfold P CFreq CCell CObs Sub Same;zf_form)
  refine ⟨T,?_⟩
  intro m hm a b D d
  obtain ⟨G,H,g,e,r⟩ := h.cc_threshold ready f hm D a b
  have eq (C) := (g C).trans (q m hm a b D d C).symm
  refine ⟨G,H,g,e,r,?_⟩
  intro x
  rw [t,h.op_mem,h.op_mem,e]
  constructor
  · rintro ⟨_,xw,n,s,J,u,v,w⟩
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp u
    have gj : G = J := h.ext fun _ => (eq _).trans (v _).symm
    subst J
    exact ⟨xw,w⟩
  rintro ⟨xw,w⟩
  exact ⟨⟨hm,a.property,b.property⟩,xw,m,_,G,rfl,eq,w⟩


def CNoCross (M : Ops V) (T U m a b x : V) :=
  ¬ (M.App T (M.op m (M.op (M.succ a) b)) x ∧ M.App U (M.op m (M.op (M.succ b) a)) x)

theorem cc_complement (W L : V) :
    ∃ P, ∀ m x, M.E m M.N → M.E x W → (M.App P m x ↔ ¬ M.App L m x) := by
  obtain ⟨P,_,e⟩ := h.graph M.N W (fun m x => ¬ M.App L m x) (by zf_form)
  exact ⟨P,fun m x hm hx => (e m x).trans ⟨fun t => t.2.2,fun t => ⟨hm,hx,t⟩⟩⟩

omit h in
theorem cc_events (e : ∀ m x, M.E m M.N → M.E x W → (M.App P m x ↔ ¬ M.App L m x))
    (hm : M.E m' M.N) (d : CEvent M W L m' D) (c : CEvent M W P m' B) :
    ∀ x, M.E x B ↔ M.E x W ∧ ¬ M.E x D := by
  intro x
  rw [d,c]
  exact ⟨fun v => ⟨v.1,fun z => (e _ _ hm v.1).mp v.2 z.2⟩,fun v =>
    ⟨v.1,(e _ _ hm v.1).mpr (fun w => v.2 ⟨v.1,w⟩)⟩⟩

theorem cc_one_gap (ready : h.CReady) (f : h.TapeLusin W F)
    (e : ∀ m x, M.E m M.N → M.E x W → (M.App P m x ↔ ¬ M.App L m x))
    (t : h.CChart F W L T) (u : h.CChart F W P U) (hm : M.E m' M.N) (a b : BN M) :
    h.TapeFull (CNoCross M T U m' a.val b.val) := by
  obtain ⟨D,d⟩ := h.cc_event W L m'
  obtain ⟨B,c⟩ := h.cc_event W P m'
  obtain ⟨_,H,_,_,l,eq⟩ := t _ hm (S a) b D d
  obtain ⟨_,J,_,_,r,eq'⟩ := u _ hm (S b) a B c
  intro k hk
  obtain ⟨O,co,w⟩ := h.cc_separate ready f (cc_events e hm d c) l r k hk
  exact ⟨O,co,fun x hx no v => w x hx no ⟨(eq x).mp v.1,(eq' x).mp v.2⟩⟩

def CAvoid (F W m D x : V) (a b : BN M) :=
  ∃ i, M.E i M.N ∧ ∀ n C, M.E n M.N → M.Sub i n → CCell M F W m n x C →
    ¬ h.CSign D C a b

theorem cc_avoid (_f : h.TapeLusin W F) (t : h.CChart F W L T)
    (hm : M.E m' M.N) (d : CEvent M W L m' D) (hx : M.E x' W)
    (neg : ¬ M.App T (M.op m' (M.op a.val b.val)) x') : h.CAvoid F W m' D x' a b := by
  obtain ⟨G,H,g,e,_,q⟩ := t _ hm a b D d
  apply Classical.byContradiction
  intro no
  apply neg
  refine (q _).mpr ((e _).mpr ⟨hx,?_⟩)
  intro i hi
  apply Classical.byContradiction
  intro miss
  apply no
  refine ⟨i,hi,?_⟩
  intro n C hn ij c s
  exact miss ⟨n,C,hn,ij,c,(g _).mpr ⟨fun _ z => ((c _).mp z).1,s⟩⟩

end
end IU872.ZF.Ops.Model
