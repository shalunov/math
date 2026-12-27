import UseFamily

/-! A fixed program index denotes a single internal family across all
binary oracles. Taking its value at a given oracle recovers exactly the
archived relative partial-recursion class. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000

variable {S B R r y : V}

/-- A uniform program supports induction over the actual pointwise rules.
Only internal closed sets occur in the induction principle. -/
def UClass (W : V) :=
  (∀ F, h.UFamily F → (∀ y, M.E y h.tape → M.App F y y) → M.E F W) ∧
  (∀ t F, M.E t M.N → h.UFamily F → (∀ y f, M.App F y f → h.UInit t f) → M.E F W) ∧
  (∀ t G A F, M.E t M.N → M.E G W → M.E A W → h.UFamily F →
    (∀ y g a f, M.App G y g → M.App A y a → M.App F y f → h.UAct t g a f) → M.E F W)

def UProgram (F : V) := h.UFamily F ∧ ∀ W, h.UClass W → M.E F W

private theorem indexed_rules (cs : ∀ G, M.E G S ↔ h.UFamily G)
    (tb : h.UTable B) :
    ∃ R, (∀ t G A F H, M.App R (M.op t (M.op G A)) F → M.App R (M.op t (M.op G A)) H → F = H) ∧
      (∀ t G A F, M.App R (M.op t (M.op G A)) F → UPoint M B t G A F) ∧
      ∀ t G A F, M.E t M.N → M.E G S → M.E A S → M.E F S →
        UPoint M B t G A F → M.App R (M.op t (M.op G A)) F := by
  let p := fun i F => ∃ t G A, i = M.op t (M.op G A) ∧ UPoint M B t G A F
  obtain ⟨R,_,e⟩ := h.graph (h.prod M.N (h.prod S S)) S p (by unfold p UPoint; zf_form)
  have point {t G A F} (q : M.App R (M.op t (M.op G A)) F) :
      h.UFamily G ∧ h.UFamily A ∧ h.UFamily F ∧ UPoint M B t G A F := by
    obtain ⟨hi,hf,t',G',A',eq,u⟩ := (e _ _).mp q
    obtain ⟨rfl,d⟩ := h.op_inj.mp eq
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp d
    obtain ⟨hg,ha⟩ := h.op_mem.mp (h.op_mem.mp hi).2
    exact ⟨(cs _).mp hg,(cs _).mp ha,(cs _).mp hf,u⟩
  refine ⟨R,?_,fun _ _ _ _ e => (point e).2.2.2,?_⟩
  · intro t G A F H u w
    obtain ⟨ug,ua,uf,op⟩ := point u
    obtain ⟨_,_,uh,op'⟩ := point w
    apply h.fun_ext uf.1 uh.1
    intro y hy f yf
    obtain ⟨g,_,yg,_⟩ := ug.1.2 _ hy
    obtain ⟨a,_,ya,_⟩ := ua.1.2 _ hy
    obtain ⟨b,_,yb,_⟩ := uh.1.2 _ hy
    have r := ((tb _ _ _ _).mp (op _ _ _ _ yg ya yf)).2.2.2.2
    have s := ((tb _ _ _ _).mp (op' _ _ _ _ yg ya yb)).2.2.2.2
    have eq := h.use_act_eq (uf.2 _ _ yf).1 (uh.2 _ _ yb).1 r s
    exact eq.symm ▸ yb
  · intro t G A F ht hg ha hf u
    exact (e _ _).mpr ⟨h.op_mem.mpr ⟨ht,h.op_mem.mpr ⟨hg,ha⟩⟩,hf,t,G,A,rfl,u⟩

/-- The same internal numbering works simultaneously for every oracle.
Defined programs are total as families of partial graphs, even when a
particular graph has no defined numerical inputs. -/
theorem use_program_codes :
    ∃ r, (∀ n F, M.App r n F → M.E n M.N ∧ h.UProgram F) ∧
      (∀ n F H, M.App r n F → M.App r n H → F = H) ∧
      ∀ y, M.E y h.tape → ∀ f, M.Partial f → h.TuringLe f y →
        ∃ n F, M.App r n F ∧ M.App F y f := by
  obtain ⟨S,cs⟩ := h.use_carrier
  obtain ⟨o,uo,seed⟩ := h.use_seed
  obtain ⟨D,detD,initD,atoms⟩ := h.use_atoms cs
  obtain ⟨B,tb⟩ := h.use_table
  obtain ⟨R,detR,actR,rule⟩ := h.indexed_rules cs tb
  obtain ⟨r,typed,det,ro,rinit,rnode,least⟩ := h.use_tree ((cs _).mpr uo) detD detR
  refine ⟨r,fun n F a => ⟨(typed _ _ a).1,(cs F).mp (typed _ _ a).2,?_⟩,det,?_⟩
  · intro W cw
    apply least W (cw.1 _ uo seed) _ _ n F a
    · exact fun i x hi hx e => cw.2.1 _ _ hi ((cs _).mp hx) (initD _ _ e)
    · intro t G A F ht wg wa hf r
      apply cw.2.2 t G A F ht wg wa ((cs _).mp hf)
      intro y g a f yg ya yf
      exact ((tb _ _ _ _).mp (actR _ _ _ _ r _ _ _ _ yg ya yf)).2.2.2.2
  intro y hy
  obtain ⟨C,e⟩ := h.sep h.uGraphs (fun f => ∃ n F, M.App r n F ∧ M.App F y f) (by zf_form)
  have insert {f} (pf : M.Partial f) {n F} (nf : M.App r n F) (yf : M.App F y f) :
      M.E f C := (e f).mpr ⟨h.use_typed pf,n,F,nf,yf⟩
  have yc := insert (h.partial_tape hy) ro (seed _ hy)
  have extend {t g a f} (ht : M.E t M.N) (cg : M.E g C) (ca : M.E a C)
      (pf : M.Partial f) (act : h.UAct t g a f) : M.E f C := by
    obtain ⟨_,i,G,ig,yg⟩ := (e _).mp cg
    obtain ⟨_,j,A,ja,ya⟩ := (e _).mp ca
    have sg := (typed _ _ ig).2
    have sa := (typed _ _ ja).2
    obtain ⟨F,uF,w⟩ := h.use_point tb ((cs _).mp sg) ((cs _).mp sa) ht act
    have sf := (cs _).mpr uF
    obtain ⟨n,nf⟩ := rnode _ _ _ _ _ _ ig ja ht sf (rule _ _ _ _ ht sg sa sf w)
    obtain ⟨b,_,yb,_⟩ := uF.1.2 _ hy
    have act' := ((tb _ _ _ _).mp (w _ _ _ _ yg ya yb)).2.2.2.2
    obtain rfl := h.use_act_eq pf (uF.2 _ _ yb).1 act act'
    exact insert pf nf yb
  have closed : M.ClosedRec h.pairTable C := by
    intro f pf gen
    rcases gen with init|⟨g,a,cg,ca,bin⟩|⟨g,cg,srch⟩
    · obtain ⟨t,F,ht,hF,op,value⟩ := atoms _ pf init
      obtain ⟨_,nf⟩ := rinit _ _ ht hF op
      exact insert pf nf (value y hy)
    · have ex : ∃ t, M.E t M.N ∧ h.UAct t g a f := by
        unfold UAct
        apply h.use_label
        exact bin.imp_right (fun v => v.imp_right Or.inl)
      obtain ⟨_,ht,act⟩ := ex
      exact extend ht cg ca pf act
    · exact extend (h.ind.2 _ (h.ind.2 _ (h.ind.2 _ h.ind.1))) cg cg pf
        (.inr (.inr (.inr ⟨rfl,srch⟩)))
  exact fun f _ recf => ((e _).mp (recf C closed yc)).2

theorem use_programs :
    ∃ r, (∀ n F, M.App r n F → M.E n M.N ∧ h.UFamily F) ∧
      (∀ n F H, M.App r n F → M.App r n H → F = H) ∧
      ∀ y, M.E y h.tape → ∀ f, M.Partial f → h.TuringLe f y →
        ∃ n F, M.App r n F ∧ M.App F y f := by
  obtain ⟨r,typed,det,complete⟩ := h.use_program_codes
  exact ⟨r,fun _ _ e => ⟨(typed _ _ e).1,(typed _ _ e).2.1⟩,det,complete⟩

/-- The evaluation graph is an actual set of pairs ((code, oracle), graph).
Persistence includes the existence of the graph at every nearby oracle. -/
theorem uniform_programs :
    ∃ R, (∀ n y f, M.App R (M.op n y) f →
        M.E n M.N ∧ M.E y h.tape ∧ M.Partial f ∧ h.TuringLe f y) ∧
      (∀ n y f g, M.App R (M.op n y) f → M.App R (M.op n y) g → f = g) ∧
      (∀ y, M.E y h.tape → ∀ f, M.Partial f → h.TuringLe f y → ∃ n, M.App R (M.op n y) f) ∧
      (∀ n y f, M.App R (M.op n y) f → ∀ z, M.E z h.tape → ∃ g, M.App R (M.op n z) g) ∧
      ∀ n y f i v, M.App R (M.op n y) f → M.App f i v →
        ∃ m, M.E m M.N ∧ ∀ z, M.E z h.tape → M.Same m y z →
          ∃ g, M.App R (M.op n z) g ∧ M.App g i v := by
  obtain ⟨r,typed,det,complete⟩ := h.use_programs
  let p := fun k f => ∃ n y F, k = M.op n y ∧ M.App r n F ∧ M.App F y f
  obtain ⟨R,_,e⟩ := h.graph (h.prod M.N h.tape) h.uGraphs p (by unfold p; zf_form)
  have eval (n y f) : M.App R (M.op n y) f ↔ ∃ F, M.App r n F ∧ M.App F y f := by
    rw [e]
    constructor
    · rintro ⟨_,_,n',y',F,d,nf,yf⟩
      obtain ⟨rfl,rfl⟩ := h.op_inj.mp d
      exact ⟨_,nf,yf⟩
    · rintro ⟨F,nf,yf⟩
      obtain ⟨hn,u⟩ := typed _ _ nf
      obtain ⟨hy,hf⟩ := h.app_mem u.1 yf
      exact ⟨h.op_mem.mpr ⟨hn,hy⟩,hf,n,y,F,rfl,nf,yf⟩
  refine ⟨R,?_,?_,?_,?_,?_⟩
  · intro n y f a
    obtain ⟨F,nf,yf⟩ := (eval _ _ _).mp a
    obtain ⟨hn,u⟩ := typed _ _ nf
    obtain ⟨pf,lf,_⟩ := u.2 _ _ yf
    exact ⟨hn,(h.app_mem u.1 yf).1,pf,lf⟩
  · intro n y f g a b
    obtain ⟨F,nf,yf⟩ := (eval _ _ _).mp a
    obtain ⟨G,ng,yg⟩ := (eval _ _ _).mp b
    obtain rfl := det _ _ _ nf ng
    exact h.app_unique (typed _ _ nf).2.1 yf yg
  · intro y hy f pf lf
    obtain ⟨n,F,nf,yf⟩ := complete _ hy _ pf lf
    exact ⟨n,(eval _ _ _).mpr ⟨F,nf,yf⟩⟩
  · intro n y f a z hz
    obtain ⟨F,nf,_⟩ := (eval _ _ _).mp a
    obtain ⟨g,_,zg,_⟩ := (typed _ _ nf).2.1.2 _ hz
    exact ⟨g,(eval _ _ _).mpr ⟨F,nf,zg⟩⟩
  · intro n y f i v a iv
    obtain ⟨F,nf,yf⟩ := (eval _ _ _).mp a
    have u := (typed _ _ nf).2
    obtain ⟨m,hm,persist⟩ := (u.2 _ _ yf).2.2 i v iv
    refine ⟨m,hm,?_⟩
    intro z hz yz
    obtain ⟨g,_,zg,_⟩ := u.1.2 _ hz
    exact ⟨g,(eval _ _ _).mpr ⟨F,nf,zg⟩,persist _ _ zg yz⟩

end IU872.ZF.Ops.Model
