import Tower824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

def height (M : Sets.{u}) (a X : M.obj) :=
  ∀ y, M.Ordinal y → (M.mem y X ↔ M.mem y a)

variable {a b X Y p : M.obj}
include h

theorem ordinal_part (p : M.obj) (oa : M.Ordinal a) (tr : M.isTrans X) (e : height M a X) :
    produced M p X a := by
  by_cases z : X = M.empty
  · have k : a = X := by
      refine h.ext _ _ fun y => ⟨fun m => (e _ (ZF.downward oa m)).mpr m,?_⟩
      exact fun v => False.elim (h.empty_spec y (z ▸ v))
    rw [k]
    exact whole h p X
  obtain ⟨x,u⟩ := h.inhabited_of_ne z
  refine bounded_subset h (Rank.F.ordinal 0) (fun _ => x) (fun _ _ => u) ?_
  intro y
  constructor
  · intro m
    have o := ZF.downward oa m
    have b := (e _ o).mpr m
    exact ⟨b,(ordinal_test tr b _).mpr o⟩
  · rintro ⟨b,g⟩
    exact (e _ ((ordinal_test tr b _).mp g)).mp b

theorem heights (p : M.obj) : ∀ a, M.Ordinal a → ∀ X, level M p a X → height M a X := by
  let q := Formula.all (.imp (F.levelF 2 3 4 1 0) (.all (.imp (Rank.F.ordinal 0)
    (equiv (.mem 0 1) (.mem 0 2)))))
  let s := push M.omega (push M.empty fun _ => p)
  refine ordinal_induction h (fun a => ∀ X, level M p a X → height M a X) q s ?_ ?_
  · intro a
    have e := fun X => F.level_ok h (push X (push a s)) 2 3 4 1 0 rfl rfl
    simp only [q,all_ok,imp_ok,e,Rank.F.ordinal_ok _,equiv_ok,mem_ok,push,s,height]
  intro a oa ih X l y oy
  rw [stage_unfold h oa l]
  constructor
  · rintro ⟨i,Y,m,t,u⟩
    rcases h.compare oy (ZF.downward oa m) with rfl|b|b
    · exact m
    · exact oa.1 _ m _ b
    · have j := produced_sub u i b
      exact False.elim (h.no_loop i ((ih i m Y t i (ZF.downward oa m)).mp j))
  · intro m
    obtain ⟨Y,t⟩ := level_exists h p y oy
    exact ⟨y,Y,m,t,ordinal_part h p oy (transitive h oy t) (ih _ m _ t)⟩

theorem all_ordinals (p : M.obj) (o : M.Ordinal a) : inside M p a := by
  obtain ⟨Y,y⟩ := level_exists h p _ (h.succ_ord o)
  exact ⟨_,_,h.succ_ord o,y,(heights h p _ (h.succ_ord o) _ y _ o).mpr
    ((h.succ_iff ..).mpr (.inl rfl))⟩

theorem member_closed {x y : M.obj} (m : inside M p x) (u : M.mem y x) : inside M p y := by
  obtain ⟨a,X,o,l,e⟩ := m
  exact ⟨_,_,o,l,(transitive h o l) _ e _ u⟩

theorem level_inside (o : M.Ordinal a) (l : level M p a X) : inside M p X := by
  obtain ⟨Y,y⟩ := level_exists h p _ (h.succ_ord o)
  exact ⟨_,_,h.succ_ord o,y,(next h o l y _).mpr (whole h p X)⟩

theorem common_level {x y : M.obj} (u : inside M p x) (v : inside M p y) :
    ∃ a X, M.Ordinal a ∧ level M p a X ∧ M.mem x X ∧ M.mem y X := by
  obtain ⟨a,X,o,l,m⟩ := u
  obtain ⟨b,Y,r,k,n⟩ := v
  rcases h.compare o r with rfl|e|e
  · obtain rfl := level_unique h p a o X Y l k
    exact ⟨_,_,o,l,m,n⟩
  · exact ⟨_,_,r,k,monotone h o r (r.1 _ e) l k _ m,n⟩
  · exact ⟨_,_,o,l,m,monotone h r o (o.1 _ e) k l _ n⟩

theorem contains_real (rp : real M p) : inside M p p := by
  obtain ⟨X,x⟩ := level_exists h p _ h.omega_ord
  have s := h.succ_ord h.omega_ord
  have t := h.succ_ord s
  obtain ⟨Y,y⟩ := level_exists h p _ s
  obtain ⟨Z,z⟩ := level_exists h p _ t
  obtain ⟨V,v⟩ := level_exists h p _ (h.succ_ord t)
  have e : ∀ i, nat M i → M.mem i X :=
    fun i m => (heights h p _ h.omega_ord _ x _ (ZF.downward h.omega_ord m)).mpr m
  refine ⟨_,_,h.succ_ord t,v,(next h t z v _).mpr (relative h ?_)⟩
  intro u m
  obtain ⟨i,j,ni,b,rfl⟩ := ZF.range_of_map rp m
  have nj := h.lt_nat (h.succ_nat (h.succ_nat h.zero_nat)) b
  have a := next h h.omega_ord x y
  exact (next h s y z _).mpr (pair_subset h _
    ((a _).mpr (pair_subset h _ (e i ni) (e i ni)))
    ((a _).mpr (pair_subset h _ (e i ni) (e j nj))))
end Brief824.Relative
