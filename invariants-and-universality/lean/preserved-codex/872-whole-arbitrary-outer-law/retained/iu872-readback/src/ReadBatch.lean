import ReadTicket

/-! An internal open set can be banned in successive clopen installments
at any prescribed schedule, provided it fits the initial price. The next
installment always lies in the previous approximation error. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

variable {i j k n m l a b x y z t r u v w O P Q C D F G A B S U H : V}

variable {f L T : V}

def Whole (O n x : V) := ∀ y, M.E y h.tape → M.Same n x y → M.E y O

theorem whole_here (hx : M.E x h.tape) (inside : h.Whole O n x) : M.E x O :=
  inside x hx (fun _ _ _ => Iff.rfl)

theorem whole_shift (e : M.Same n x y) (inside : h.Whole O n x) : h.Whole O n y :=
  fun z hz yz => inside z hz (same_join e yz)

theorem whole_eventual (opn : h.CapOpen O) (xo : M.E x O) :
    ∃ n, M.E n M.N ∧ ∀ m, M.Sub n m → h.Whole O m x := by
  obtain ⟨n,c,hn,fc,cx,ok⟩ := opn.2 _ xo
  refine ⟨n,hn,?_⟩
  intro m le y hy same
  apply ok _ hy
  intro t ct
  obtain ⟨i,v,hi,_,rfl⟩ := fc.1 _ ct
  exact (same i (le _ hi) v).mp (cx _ ct)

def Cuts (f O L : V) := M.IsFun L M.N M.N ∧ ∀ n m, M.App L n m →
  M.Sub n m ∧ ∀ k, M.App f (M.succ n) k → ∃ P, h.PrefixCap k h.tape P ∧
    ∀ t, M.E t O → ¬ h.Whole O m t → M.E t P

theorem cuts_exists (ff : M.IsFun f M.N M.N) (opn : h.CapOpen O) : ∃ L, h.Cuts f O L := by
  obtain ⟨T,et⟩ := h.cap_table
  let p := fun n m => M.Sub n m ∧ ∀ k, M.App f (M.succ n) k → ∃ P, M.App T k P ∧
    ∀ t, M.E t O → ¬ h.Whole O m t → M.E t P
  have tot (n) (hn : M.E n M.N) : ∃ m, M.E m M.N ∧ p n m := by
    obtain ⟨k,hk,fk,uniq⟩ := ff.2 _ (h.ind.2 _ hn)
    obtain ⟨b,Q,hb,cq,near⟩ := h.coin_approx_prefix opn.1 opn.2 hk
    obtain ⟨m,hm,nm,bm⟩ := h.take_max hn hb
    refine ⟨m,hm,nm,?_⟩
    intro j fj
    obtain rfl := uniq _ fj
    refine ⟨Q,(et _ _).mpr ⟨hk,cq⟩,?_⟩
    intro t to' no
    apply Classical.byContradiction
    intro nq
    apply no
    intro y hy same
    obtain ⟨c,fc,ct⟩ := h.dyadic_restrict (h.nat_props hb).1 (h.space_iff.mp (opn.1 _ to'))
    apply near t to' nq y hy c fc ct
    intro w cw
    obtain ⟨i,v,hi,_,rfl⟩ := fc.1 _ cw
    exact (same i (bm i hi) v).mp (ct _ cw)
  obtain ⟨L,fl,el⟩ := h.least_map M.N p (by unfold p Whole Same Sub; zf_form) tot
  refine ⟨L,fl,?_⟩
  intro n m nm
  obtain ⟨le,ex⟩ := (el _ _ nm).1
  refine ⟨le,?_⟩
  intro k fk
  obtain ⟨P,tp,hit⟩ := ex _ fk
  exact ⟨P,((et _ _).mp tp).2,hit⟩

def StepCore (L O n x : V) := ∃ m, M.App L n m ∧ h.Whole O m x

def Batch (L O n x : V) :=
  h.StepCore L O n x ∧ ∀ i, M.E i M.N → n = M.succ i → ¬ h.StepCore L O i x

theorem batch_hit (cut : h.Cuts f O L) (opn : h.CapOpen O) (xo : M.E x O) :
    ∃ n, M.E n M.N ∧ h.Batch L O n x := by
  obtain ⟨a,ha,inside⟩ := h.whole_eventual opn xo
  obtain ⟨m,_,am,_⟩ := cut.1.2 _ ha
  obtain ⟨n,hn,ok,low⟩ := h.cap_min (fun n => h.StepCore L O n x)
    (by unfold StepCore Whole Same; zf_form) ⟨a,ha,m,am,inside _ (cut.2 _ _ am).1⟩
  exact ⟨n,hn,ok,fun i _ e => low i (e.symm ▸ h.ord_next)⟩

theorem batch_window (cut : h.Cuts f O L) (hn : M.E n M.N)
    (e : ∀ t, M.E t B ↔ M.E t h.tape ∧ h.Batch L O n t) :
    ∃ m, M.E m M.N ∧ h.Window m B := by
  obtain ⟨a,ha,na,ua⟩ := cut.1.2 _ hn
  have old : ∃ l, M.E l M.N ∧ M.Sub a l ∧ ∀ i, M.E i M.N → n = M.succ i →
      ∀ m, M.App L i m → M.Sub m l := by
    rcases h.predecessor hn with rfl|⟨i,hi,rfl⟩
    · exact ⟨a,ha,fun _ e' => e',fun _ _ eq => (h.succ_ne_zero eq.symm).elim⟩
    obtain ⟨b,hb,_,ub⟩ := cut.1.2 _ hi
    obtain ⟨l,hl,al,bl⟩ := h.take_max ha hb
    refine ⟨l,hl,al,?_⟩
    intro j _ eq m jm
    obtain rfl := h.succ_cancel eq
    exact (ub _ jm).symm ▸ bl
  obtain ⟨l,hl,al,prev⟩ := old
  refine ⟨l,hl,fun _ u => ((e _).mp u).1,?_⟩
  intro t tb v hv same
  obtain ⟨_,⟨m,nm,hit⟩,no⟩ := (e _).mp tb
  obtain rfl := ua _ nm
  refine (e _).mpr ⟨hv,⟨_,na,h.whole_shift (same_cut same al) hit⟩,?_⟩
  rintro i hi eq ⟨j,ij,inside⟩
  exact no i hi eq ⟨_,ij,h.whole_shift (same_flip (same_cut same (prev _ hi eq _ ij))) inside⟩

end
end IU872.ZF.Ops.Model

