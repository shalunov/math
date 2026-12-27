import FreeWordCarrier16410

/-! Deterministic actual push/cancel transition on the internally finite
reduced-word carrier, without a free-group carrier as an assumption. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000

namespace IU16410.FreeWord
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

def CanCancel (M : ZFCModel.{0}) (opp n f a : M.obj) : Prop :=
  ∃ i b, n = M.succ i ∧ M.atPair f i b ∧ M.atPair opp b a

theorem dCanCancel (M : ZFCModel.{0}) (opp n f a : Nat) :
    M.D (fun s => CanCancel M (s opp) (s n) (s f) (s a)) := by
  unfold CanCancel
  sets16410

def StackUpdate (M : ZFCModel.{0}) (opp n f a j g : M.obj) : Prop :=
  (n = M.succ j ∧ Prefix M g f ∧
    ∃ b, M.atPair f j b ∧ M.atPair opp b a) ∨
    (j = M.succ n ∧ Prefix M f g ∧ M.atPair g n a ∧ ¬CanCancel M opp n f a)

theorem dStackUpdate (M : ZFCModel.{0}) (opp n f a j g : Nat) :
    M.D (fun s => StackUpdate M (s opp) (s n) (s f) (s a) (s j) (s g)) := by
  unfold StackUpdate
  apply D.either
  · refine (D.succEq M n j).both ((dPrefix M g f).both ?_)
    exact D.some ((D.atPair M (f+1) (j+1) 0).both (D.atPair M (opp+1) 0 (a+1)))
  · exact (D.succEq M j n).both ((dPrefix M f g).both
      ((D.atPair M g n a).both (dCanCancel M opp n f a).neg))

def Step (M : ZFCModel.{0}) (opp w a out : M.obj) : Prop :=
  ∃ n f j g, w = M.ordered n f ∧ out = M.ordered j g ∧ StackUpdate M opp n f a j g

theorem dStep (M : ZFCModel.{0}) (opp w a out : Nat) :
    M.D (fun s => Step M (s opp) (s w) (s a) (s out)) := by
  unfold Step
  iterate 4 apply D.some
  exact (D.orderedEq M (w+4) 3 2).both ((D.orderedEq M (out+4) 1 0).both
    (dStackUpdate M (opp+4) 3 2 (a+4) 1 0))

theorem step_read {opp n f a j g : M.obj} :
    Step M opp (M.ordered n f) a (M.ordered j g) ↔ StackUpdate M opp n f a j g := by
  constructor
  · rintro ⟨i,u,k,v,ei,ek,h⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj ei
    obtain ⟨rfl,rfl⟩ := ordered_inj ek
    exact h
  · exact fun h => ⟨n,f,j,g,rfl,rfl,h⟩

private theorem previous {i j : M.obj} (hj : M.mem j M.omega) (e : j = M.succ i) :
    M.mem i M.omega :=
  M.omega_ord.1 _ hj _ (e.symm ▸ (M.mem_succ i i).mpr (.inr rfl))

private theorem read_old {A n f g i z : M.obj}
    (F : M.Map f n A) (G : M.Map g (M.succ n) A) (inG : Prefix M f g)
    (hi : M.mem i n) (read : M.atPair g i z) : M.atPair f i z := by
  have p := (F.2 i hi).2
  exact ((map_at G (inG _ _ p)).symm.trans (map_at G read)) ▸ p

theorem reduced_append {A opp n f a g : M.obj}
    (F : M.Map f n A) (G : M.Map g (M.succ n) A) (hn : M.mem n M.omega)
    (pre : Prefix M f g) (last : M.atPair g n a) (r : Reduced M opp f)
    (no : ¬CanCancel M opp n f a) : Reduced M opp g := by
  intro i j x y e p q cross
  rcases (M.mem_succ n j).mp (pair_domain G q).1 with jn|ej
  · have ij : M.mem i j := e.symm ▸ (M.mem_succ i i).mpr (.inr rfl)
    have iN := M.omega_ord.2.1 _ hn _ jn _ ij
    exact r i j x y e (read_old F G pre iN p) (read_old F G pre jn q) cross
  · have en : n = M.succ i := ej.symm.trans e
    have iN : M.mem i n := en.symm ▸ (M.mem_succ i i).mpr (.inr rfl)
    have ea : y = a := (map_at G (ej ▸ q)).symm.trans (map_at G last)
    exact no ⟨i,x,en,read_old F G pre iN p,ea ▸ cross⟩

theorem step_exists {A opp w a : M.obj} (W : Code M A M.omega opp w) (ha : M.mem a A) :
    ∃ out, Code M A M.omega opp out ∧ Step M opp w a out := by
  classical
  obtain ⟨n,f,rfl,hn,hf,red⟩ := W
  by_cases h : CanCancel M opp n f a
  · obtain ⟨j,b,e,eb,ba⟩ := h
    have jn := previous hn e
    obtain ⟨g,hg,pre⟩ := restrict_prefix hf
      (show M.sub j n from fun i hi => e.symm ▸ (M.mem_succ j i).mpr (.inl hi))
    exact ⟨M.ordered j g,(code_read (M := M)).mpr ⟨jn,hg,reduced_prefix pre red⟩,
      step_read.mpr (.inl ⟨e,pre,b,eb,ba⟩)⟩
  · obtain ⟨g,hg,pre,last⟩ := append_map hf ha
    exact ⟨M.ordered (M.succ n) g,(code_read (M := M)).mpr
      ⟨M.laws.infinity.1.2 _ hn,hg,reduced_append hf hg hn pre last red h⟩,
      step_read.mpr (.inr ⟨rfl,pre,last,h⟩)⟩

private theorem append_unique {A n f a g h : M.obj}
    (F : M.Map f n A) (G : M.Map g (M.succ n) A) (H : M.Map h (M.succ n) A)
    (p : Prefix M f g) (q : Prefix M f h) (lastG : M.atPair g n a)
    (lastH : M.atPair h n a) : g = h := by
  have eq (i : M.obj) (hi : M.mem i (M.succ n)) : M.app g i = M.app h i := by
    rcases (M.mem_succ _ _).mp hi with iN|rfl
    · exact (map_at G (p _ _ (F.2 _ iN).2)).trans (map_at H (q _ _ (F.2 _ iN).2)).symm
    · exact (map_at G lastG).trans (map_at H lastH).symm
  apply M.laws.ext
  intro u
  constructor
  · intro hu
    obtain ⟨i,hi,e⟩ := G.1 _ hu
    rw [e,eq _ hi]
    exact (H.2 _ hi).2
  · intro hu
    obtain ⟨i,hi,e⟩ := H.1 _ hu
    rw [e,← eq _ hi]
    exact (G.2 _ hi).2

theorem step_unique {A opp w a u v : M.obj}
    (W : Code M A M.omega opp w) (U : Code M A M.omega opp u)
    (V : Code M A M.omega opp v) (p : Step M opp w a u) (q : Step M opp w a v) : u = v := by
  obtain ⟨n,f,rfl,_,F,_⟩ := W
  obtain ⟨j,g,rfl,jN,G,_⟩ := U
  obtain ⟨k,h,rfl,kN,H,_⟩ := V
  rcases step_read.mp p with ⟨ep,pr,b,pb,ba⟩|⟨rfl,pr,pa,np⟩ <;>
    rcases step_read.mp q with ⟨eq,qr,c,qc,ca⟩|⟨rfl,qr,qa,nq⟩
  · have e := M.succ_inj jN kN (ep.symm.trans eq)
    subst k
    rw [prefix_unique G H F pr qr]
  · exact (nq ⟨_,b,ep,pb,ba⟩).elim
  · exact (np ⟨_,c,eq,qc,ca⟩).elim
  · rw [append_unique F G H pr qr pa qa]

/-- The transition is a single actual set function for all reduced
stacks and every letter in the alphabet. -/
theorem transition_table {A opp W : M.obj} (char : ∀ w, M.mem w W ↔ Code M A M.omega opp w) :
    ∃ P F, M.Product W A P ∧ M.Map F P W ∧
      ∀ w a, M.mem w W → M.mem a A → Step M opp w a (M.app F (M.ordered w a)) := by
  obtain ⟨P,hP⟩ := M.cartesian W A
  obtain ⟨F,hF⟩ := M.relate P W (M.env opp)
    (fun s => ∃ w a, s 0 = M.ordered w a ∧ Step M (s 2) w a (s 1))
    (D.some (D.some ((D.orderedEq M 2 1 0).both (dStep M 7 1 0 3))))
  change M.Rel P W F (fun t out => ∃ w a, t = M.ordered w a ∧ Step M opp w a out) at hF
  obtain ⟨fm,read⟩ := Rel.map hF (fun t ht => by
    obtain ⟨w,a,hw,ha,rfl⟩ := (hP _).mp ht
    obtain ⟨out,hOut,hStep⟩ := step_exists ((char _).mp hw) ha
    refine ⟨out,(char _).mpr hOut,⟨w,a,rfl,hStep⟩,?_⟩
    rintro other hOther ⟨v,b,e,s⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    exact step_unique ((char _).mp hw) ((char _).mp hOther) hOut s hStep)
  refine ⟨P,F,hP,fm,fun w a hw ha => ?_⟩
  obtain ⟨v,b,e,s⟩ := read _ ((hP _).mpr ⟨w,a,hw,ha,rfl⟩)
  obtain ⟨rfl,rfl⟩ := ordered_inj e
  exact s

end IU16410.FreeWord
