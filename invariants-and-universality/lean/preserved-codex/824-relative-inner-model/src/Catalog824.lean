import InnerZF824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

def catalog (M : Sets.{u}) (C : M.obj) :=
  syntaxTree M C ∧ ∀ n k a b, nat M n → legal M C n k a b → M.atPair C n (node M k a b)
def finiteLevel (M : Sets.{u}) (X : M.obj) :=
  M.sub M.omega X ∧ ∀ x y, M.mem x X → M.mem y X → M.mem (M.pair x y) X

variable {C D X : M.obj}
include h
theorem finite_level : ∃ X, finiteLevel M X := by
  let p := M.empty
  have o := h.omega_ord
  obtain ⟨X,l⟩ := level_exists h p _ o
  have w : limit M M.omega := ⟨o,h.ne_empty h.zero_nat,fun _ m => h.succ_nat m⟩
  have u : ∀ i, M.mem i M.omega → ∀ Y, level M p i Y → ∀ x y,
      M.mem x Y → M.mem y Y → M.mem (M.pair x y) X :=
    fun i ni Y v x y a b => (stage_unfold h o l _).mpr ⟨_,_,ni,v,pair_subset h _ a b⟩
  refine ⟨X,fun i m => (heights h _ _ o _ l i (ZF.downward o m)).mpr m,?_⟩
  intro x y m n
  obtain ⟨i,Y,a,v,g⟩ := (at_limit h w l _).mp m
  obtain ⟨j,Z,b,t,r⟩ := (at_limit h w l _).mp n
  have oi := ZF.downward o a
  have oj := ZF.downward o b
  rcases h.compare oi oj with rfl|e|e
  · obtain rfl := level_unique h p _ oi _ _ v t
    exact u _ a _ v _ _ g r
  · exact u _ b _ t _ _ (monotone h oi oj (oj.1 _ e) v t _ g) r
  · exact u _ a _ v _ _ g (monotone h oj oi (oi.1 _ e) t v _ r)

theorem syntax_ind (t : syntaxTree M C) (P : M.obj → M.obj → Prop)
    (q : Formula) (s : Nat → M.obj)
    (defn : ∀ i, q.holds M.mem (push i s) ↔ ∃ c, M.atPair C i c ∧ ¬P i c)
    (step : ∀ i k a b, nat M i → legal M C i k a b →
      (∀ j, M.mem j i → ∀ c, M.atPair C j c → P j c) → P i (node M k a b)) :
    ∀ i c, M.atPair C i c → P i c := by
  obtain ⟨S,g⟩ := h.separation q s M.omega
  have e : ∀ i, M.mem i S ↔ nat M i ∧ ∃ c, M.atPair C i c ∧ ¬P i c :=
    fun i => (g _).trans (and_congr Iff.rfl (defn _))
  intro i c u
  apply Classical.byContradiction
  intro b
  obtain ⟨j,y,minj⟩ := h.foundation S (h.ne_empty ((e i).mpr ⟨(t _ _ u).1,c,u,b⟩))
  obtain ⟨m,d,v,z⟩ := (e j).mp y
  obtain ⟨_,k,l,r,rfl,w⟩ := t _ _ v
  exact z (step j k l r m w fun f a c d => Classical.byContradiction fun bad =>
    minj _ a ((e f).mpr ⟨h.lt_nat m a,c,d,bad⟩))

theorem captured (k : catalog M C) (u : syntaxTree M D) : extendsTree M D C := by
  refine syntax_ind h u (M.atPair C)
    (someQ (both (cell 2 1 0) (neg (cell 3 1 0)))) (push D fun _ => C) ?_ ?_
  · intro i
    simp only [some_ok,both_ok,cell_ok _ h,neg_ok,push]
  intro i l a b ni z ih
  have f : ∀ c, below M D i c → below M C i c :=
    fun c ⟨j,m,e⟩ => ⟨j,m,ih _ m _ e⟩
  apply k.2 _ _ _ _ ni
  rcases z with z|⟨e,y,v⟩|⟨e,y,v⟩
  · exact .inl z
  · exact .inr (.inl ⟨e,f _ y,f _ v⟩)
  · exact .inr (.inr ⟨e,f _ y,v⟩)

theorem bounded_syntax (v : finiteLevel M X) (t : syntaxTree M C) :
    ∀ i c, M.atPair C i c → M.mem c X := by
  refine syntax_ind h t (fun _ c => M.mem c X)
    (someQ (both (cell 2 1 0) (neg (.mem 0 3)))) (push C fun _ => X) ?_ ?_
  · intro i
    simp only [some_ok,both_ok,cell_ok _ h,neg_ok,mem_ok,push]
  intro i k a b _ z ih
  have d : ∀ u w, M.mem u X → M.mem w X → M.mem (M.ordered u w) X :=
    fun _ _ e f => v.2 _ _ (v.2 _ _ e e) (v.2 _ _ e f)
  have y : ∀ c, below M C i c → M.mem c X := fun _ ⟨j,m,b⟩ => ih _ m _ b
  have num := fun n => v.1 _ (number_nat h n)
  rcases z with ⟨e,u,r⟩|⟨rfl,u,r⟩|⟨rfl,u,rfl⟩
  · have l : M.mem k X := by rcases e with rfl|rfl|rfl;exact num 0;exact num 1;exact num 2
    exact d _ _ l (d _ _ (v.1 _ u) (v.1 _ r))
  · exact d _ _ (num 3) (d _ _ (y _ u) (y _ r))
  · exact d _ _ (num 4) (d _ _ (y _ u) (y _ u))
end Brief824.Relative
