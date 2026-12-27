import NameClosure824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {p X C a b : M.obj}
include h
theorem expression_named (p : M.obj) (e : expression M C) : named M p C := by
  obtain ⟨D,d,n,_,r⟩ := e
  let s := push D (push M.omega (push M.empty fun _ => p))
  refine syntax_ind h d (fun _ c => named M p c)
    (someQ (both (cell 2 1 0) (neg (F.namedF 3 4 5 0)))) s ?_ ?_ n C r
  · intro i
    have g := fun c => F.named_ok h (push c (push i s)) 3 4 5 0 rfl rfl
    simp only [some_ok,both_ok,cell_ok _ h,neg_ok,g,push,s]
  intro i k x y _ z ih
  have f : ∀ c, below M D i c → named M p c := fun _ ⟨l,u,w⟩ => ih _ u _ w
  have q := fun l => nat_name h p (number_nat h l)
  rcases z with ⟨v,m,t⟩|⟨rfl,m,t⟩|⟨rfl,m,rfl⟩
  · have l : named M p k := by rcases v with rfl|rfl|rfl;exact q 0;exact q 1;exact q 2
    exact ordered_name h l (ordered_name h (nat_name h _ m) (nat_name h _ t))
  · exact ordered_name h (q 3) (ordered_name h (f _ m) (f _ t))
  · exact ordered_name h (q 4) (ordered_name h (f _ m) (f _ m))

theorem finite_named (g : ∀ x, M.mem x X → named M p x) :
    ∀ n, nat M n → ∀ s, M.Map s n X → named M p s := by
  let v := push X (push M.omega (push M.empty fun _ => p))
  refine h.omega_induction (fun n => ∀ s, M.Map s n X → named M p s)
    (.all (.imp (mapGraph 0 1 2) (F.namedF 3 4 5 0))) v ?_ ?_ ?_
  · intro i
    have y := fun s => F.named_ok h (push s (push i v)) 3 4 5 0 rfl rfl
    simp only [all_ok,imp_ok,mapGraph_ok h,y,push,v]
  · intro s m
    have z : s = M.empty := by
      refine h.ext _ _ fun t => iff_of_false ?_ (h.empty_spec t)
      intro u
      obtain ⟨x,e,_⟩ := m.1 _ u
      exact h.empty_spec x e
    rw [z]
    exact nat_name h _ h.zero_nat
  intro n nn ih s m
  let t := M.ordered n (M.app s n)
  obtain ⟨f,e⟩ := h.separation (neg (.eq 0 1)) (fun _ => t) s
  have u : ∀ y, M.mem y f ↔ M.mem y s ∧ y ≠ t := fun y => e y
  have d : ∀ i, M.mem i n → M.mem (M.app s i) X ∧ M.atPair f i (M.app s i) := by
    intro i a
    obtain ⟨q,r⟩ := m.2 i ((h.succ_iff ..).mpr (.inr a))
    refine ⟨q,(u _).mpr ⟨r,?_⟩⟩
    intro b
    have y := (h.ordered_inj b).1
    exact h.no_loop n (y ▸ a)
  have w : ∀ i, M.mem i n → M.app f i = M.app s i := by
    intro i a
    exact h.application _ _ _ (d _ a).2 (fun _ b => (h.fmap m ((u _).mp b).1).2.symm)
  have k : M.Map f n X := by
    constructor
    · intro y a
      obtain ⟨b,z⟩ := (u _).mp a
      obtain ⟨i,q,rfl⟩ := m.1 _ b
      rcases (h.succ_iff ..).mp q with rfl|a'
      · exact False.elim (z rfl)
      · exact ⟨_,a',by rw [w _ a']⟩
    · intro i a
      rw [w _ a]
      exact d i a
  have y := m.2 n ((h.succ_iff ..).mpr (.inl rfl))
  have z : s = adjoin M f t := by
    apply h.ext
    intro x
    rw [adjoin,h.add_iff,u]
    constructor
    · intro b
      by_cases e : x = t
      · exact .inr e
      · exact .inl ⟨b,e⟩
    · rintro (⟨b,_⟩|rfl)
      · exact b
      · exact y.2
  exact z.symm ▸ adjoin_name h (ih f k) (ordered_name h (nat_name h p nn) (g _ y.1))

theorem level_named (p : M.obj) :
    ∀ a, M.Ordinal a → ∀ X, level M p a X → ∀ t, M.mem t X → named M p t := by
  let v := push M.omega (push M.empty fun _ => p)
  let q := Formula.all (.imp (F.levelF 2 3 4 1 0)
    (.all (.imp (.mem 0 1) (F.namedF 3 4 5 0))))
  refine ordinal_induction h (fun a => ∀ X, level M p a X → ∀ t, M.mem t X → named M p t)
    q v ?_ ?_
  · intro i
    have u := fun X => F.level_ok h (push X (push i v)) 2 3 4 1 0 rfl rfl
    have r := fun X t => F.named_ok h (push t (push X (push i v))) 3 4 5 0 rfl rfl
    simp only [q,all_ok,imp_ok,u,mem_ok,r,push,v]
  intro i o ih Y t b m
  obtain ⟨j,X,e,l,c,s,g,u,z⟩ := (stage_unfold h o t _).mp m
  have r := ZF.downward o e
  have d : named M p s := by
    obtain ⟨n,y,k⟩ := u
    exact finite_named h (ih _ e _ l) _ y s k
  exact composite h (ZF.downward h.omega_ord (number_nat h 3)) (ordinal_name h p r)
    (ordered_name h (expression_named h p g) d) (.inr (.inr ⟨rfl,r,X,c,s,rfl,l,g,u,z⟩))

theorem named_of_inside (m : inside M p a) : named M p a := by
  obtain ⟨i,X,o,l,t⟩ := m
  exact level_named h p i o X l a t
end Brief824.Relative
