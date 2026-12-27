import UseLocal

/-! A program denotes one internal family of partial graphs. Every family
in the carrier has a graph at every oracle and finite use at each defined
input. This carrier is closed under pointwise application of the rules. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000

variable {G A F H y t g a f S B : V}

noncomputable def uGraphs : V := M.pow (h.prod M.N M.N)

def UFamily (F : V) :=
  M.IsFun F h.tape h.uGraphs ∧ ∀ y f, M.App F y f →
    M.Partial f ∧ h.TuringLe f y ∧ ULocal M F y f

theorem use_carrier : ∃ S, ∀ F, M.E F S ↔ h.UFamily F := by
  let p := fun F => ∀ y f, M.App F y f → M.Partial f ∧ h.TuringLe f y ∧ ULocal M F y f
  have fo : M.FO p := by
    unfold p
    apply FO.all
    apply FO.all
    apply FO.imp
    · zf_form
    apply FO.and
    · unfold Partial
      zf_form
    apply FO.and
    · exact FO.subst₂ (p := h.TuringLe) h.turing_fo .last (.prev .last)
    · unfold ULocal UValue Same
      zf_form
  obtain ⟨S,e⟩ := h.sep (h.space h.tape h.uGraphs) p fo
  exact ⟨S,fun _ => (e _).trans (and_congr h.space_iff Iff.rfl)⟩

theorem use_typed (p : M.Partial f) : M.E f h.uGraphs :=
  h.pow.mpr (fun _ e => h.prod_iff.mpr (p.1 _ e))

theorem use_seed : ∃ F, h.UFamily F ∧ ∀ y, M.E y h.tape → M.App F y y := by
  obtain ⟨F,ff,e⟩ := h.function h.tape h.uGraphs (fun y f => f = y) (by zf_form)
    (fun y hy => ⟨y,h.use_typed (h.partial_tape hy),rfl,fun _ _ u => u⟩)
  refine ⟨F,⟨ff,?_⟩,fun _ hy => (e _ _).mpr ⟨hy,h.use_typed (h.partial_tape hy),rfl⟩⟩
  intro y f yf
  obtain ⟨hy,_,rfl⟩ := (e _ _).mp yf
  have py := h.partial_tape hy
  refine ⟨py,h.turing_refl _,?_⟩
  intro i v iv
  refine ⟨_,h.ind.2 _ (h.use_mem py iv).1,?_⟩
  intro z r zr same
  obtain rfl := ((e _ _).mp zr).2.2
  exact (same i h.ord_next v).mp iv

def UInit (t f : V) := ULabel M t
  (∀ i j, M.E i M.N → (M.App f i j ↔ j = M.zero))
  (∀ i j, M.E i M.N → (M.App f i j ↔ j = M.succ i))
  (∀ i j, M.E i M.N → (M.App f i j ↔ ∃ k, M.Enc h.pairTable j k i))
  (∀ i j, M.E i M.N → (M.App f i j ↔ ∃ k, M.Enc h.pairTable k j i))

theorem use_atoms (carrier : ∀ F, M.E F S ↔ h.UFamily F) :
    ∃ D, (∀ t F H, M.App D t F → M.App D t H → F = H) ∧
      (∀ t F, M.App D t F → ∀ y f, M.App F y f → h.UInit t f) ∧
      ∀ f, M.Partial f → M.Initial h.pairTable f →
        ∃ t F, M.E t M.N ∧ M.E F S ∧ M.App D t F ∧ ∀ y, M.E y h.tape → M.App F y f := by
  let p := fun t F => ∀ y f, M.App F y f → h.UInit t f
  obtain ⟨D,_,ed⟩ := h.graph M.N S p (by unfold p UInit ULabel Enc; zf_form)
  refine ⟨D,?_,fun _ _ a => ((ed _ _).mp a).2.2,?_⟩
  · intro t F H d e
    obtain ⟨_,sF,rF⟩ := (ed _ _).mp d
    obtain ⟨_,sH,rH⟩ := (ed _ _).mp e
    have u := (carrier _).mp sF
    have w := (carrier _).mp sH
    apply h.fun_ext u.1 w.1
    intro y hy f yf
    obtain ⟨a,_,ya,_⟩ := w.1.2 _ hy
    have eq : f = a := by
      apply h.use_ext (u.2 _ _ yf).1 (w.2 _ _ ya).1
      intro i j hi
      rcases h.use_labels (rF _ _ yf) (rH _ _ ya) with
        ⟨v,b⟩|⟨v,b⟩|⟨v,b⟩|⟨v,b⟩ <;> exact (v i j hi).trans (b i j hi).symm
    exact eq.symm ▸ ya
  · intro f pf init
    have ex : ∃ t, M.E t M.N ∧ h.UInit t f := by
      unfold UInit
      apply h.use_label
      exact init
    obtain ⟨t,ht,tf⟩ := ex
    obtain ⟨F,ff,c⟩ := h.const_fun h.tape (h.use_typed pf)
    have eq {y g} (yg : M.App F y g) : g = f :=
      h.app_unique ff yg (c _ (h.app_mem ff yg).1)
    have sF : M.E F S := by
      refine (carrier _).mpr ⟨ff,?_⟩
      intro y g yg
      obtain rfl := eq yg
      refine ⟨pf,fun _ closed _ => closed _ pf (.inl init),?_⟩
      exact fun _ _ v => ⟨_,h.ind.1,fun _ _ zr _ => (eq zr).symm ▸ v⟩
    exact ⟨t,F,ht,sF,(ed _ _).mpr ⟨ht,sF,fun _ _ yg => (eq yg).symm ▸ tf⟩,c⟩

def UTable (B : V) := ∀ t g a f, M.App B (M.op t (M.op g a)) f ↔
  M.E t M.N ∧ M.E g h.uGraphs ∧ M.E a h.uGraphs ∧ M.E f h.uGraphs ∧ h.UAct t g a f

theorem use_table : ∃ B, h.UTable B := by
  let p := fun i f => ∃ t g a, i = M.op t (M.op g a) ∧ h.UAct t g a f
  obtain ⟨B,_,e⟩ := h.graph (h.prod M.N (h.prod h.uGraphs h.uGraphs)) h.uGraphs p
    (by unfold p UAct ULabel SearchRule PrimTrace Enc; zf_form)
  refine ⟨B,?_⟩
  intro t g a f
  rw [e,h.op_mem,h.op_mem]
  constructor
  · rintro ⟨⟨ht,hg,ha⟩,hf,t',g',a',eq,r⟩
    obtain ⟨rfl,eg⟩ := h.op_inj.mp eq
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp eg
    exact ⟨ht,hg,ha,hf,r⟩
  · rintro ⟨ht,hg,ha,hf,r⟩
    exact ⟨⟨ht,hg,ha⟩,hf,t,g,a,rfl,r⟩

def UPoint (M : Ops V) (B t G A F : V) :=
  ∀ y g a f, M.App G y g → M.App A y a → M.App F y f → M.App B (M.op t (M.op g a)) f

theorem use_point (table : h.UTable B) (hg : h.UFamily G) (ha : h.UFamily A)
    (ht : M.E t M.N) (valid : h.UAct t g a f) :
    ∃ F, h.UFamily F ∧ UPoint M B t G A F := by
  let q := fun y f => M.Partial f ∧ ∃ g a, M.App G y g ∧ M.App A y a ∧ M.App B (M.op t (M.op g a)) f
  have tot (y) (hy : M.E y h.tape) : ∃ f, M.E f h.uGraphs ∧ q y f ∧
      ∀ v, M.E v h.uGraphs → q y v → v = f := by
    obtain ⟨g,hG,yg,ug⟩ := hg.1.2 _ hy
    obtain ⟨a,hA,ya,ua⟩ := ha.1.2 _ hy
    obtain ⟨f,pf,act⟩ := h.use_act_exists valid (hg.2 _ _ yg).1 (ha.2 _ _ ya).1
    have hf := h.use_typed pf
    refine ⟨f,hf,⟨pf,g,a,yg,ya,(table _ _ _ _).mpr ⟨ht,hG,hA,hf,act⟩⟩,?_⟩
    rintro v _ ⟨pv,b,c,yb,yc,e⟩
    obtain rfl := ug _ yb
    obtain rfl := ua _ yc
    exact h.use_act_eq pv pf ((table _ _ _ _).mp e).2.2.2.2 act
  obtain ⟨F,ff,d⟩ := h.function h.tape h.uGraphs q (by unfold q Partial; zf_form) tot
  have point : UPoint M B t G A F := by
    intro y g a f yg ya yf
    obtain ⟨_,_,_,b,c,yb,yc,e⟩ := (d _ _).mp yf
    obtain rfl := h.app_unique hg.1 yg yb
    obtain rfl := h.app_unique ha.1 ya yc
    exact e
  refine ⟨F,⟨ff,?_⟩,point⟩
  intro y f yf
  obtain ⟨_,_,pf,g,a,yg,ya,b⟩ := (d _ _).mp yf
  have act := ((table _ _ _ _).mp b).2.2.2.2
  obtain ⟨_,lg,rg⟩ := hg.2 _ _ yg
  obtain ⟨_,la,ra⟩ := ha.2 _ _ ya
  refine ⟨pf,?_,?_⟩
  · intro C cc yc
    have cg := lg C cc yc
    have ca := la C cc yc
    apply cc _ pf
    rcases act with ⟨_,r⟩|⟨_,r⟩|⟨_,r⟩|⟨_,r⟩
    · exact .inr (.inl ⟨g,a,cg,ca,.inl r⟩)
    · exact .inr (.inl ⟨g,a,cg,ca,.inr (.inl r)⟩)
    · exact .inr (.inl ⟨g,a,cg,ca,.inr (.inr r)⟩)
    · exact .inr (.inr ⟨g,cg,r⟩)
  · intro i v fv
    obtain ⟨m,hm,persist⟩ := h.use_act_local rg ra act fv
    refine ⟨m,hm,?_⟩
    intro z r zr same
    obtain ⟨_,_,_,g',a',zg,za,e⟩ := (d _ _).mp zr
    exact persist _ _ _ _ zg za same ((table _ _ _ _).mp e).2.2.2.2

end IU872.ZF.Ops.Model
