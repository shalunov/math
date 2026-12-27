import CoinHalf824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

open Relative
def escapes (M : Sets.{u}) (U t : M.obj) :=
  ∀ n, nat M n → ∃ l s, nat M l ∧ M.mem n l ∧ M.Map s l M.two ∧ M.sub t s ∧ ¬covered M U l s
def treeNodes (M : Sets.{u}) (U X : M.obj) :=
  ∀ t, M.mem t X ↔ env M M.two t ∧ escapes M U t
variable {U X : M.obj}
include h

theorem tree_set (U : M.obj) : ∃ X, treeNodes M U X := by
  obtain ⟨H,v⟩ := Game.finite_domain h
  let p := Formula.all (.imp (.mem 0 2)
    (someQ (someQ (both (.mem 1 4) (both (.mem 2 1) (both (mapGraph 0 1 5)
      (both (subF 3 0) (neg (atLevelF 4 5 6 1 0)))))))))
  let y := push M.omega (push M.two fun _ => U)
  obtain ⟨X,e⟩ := h.separation p y H
  refine ⟨X,?_⟩
  intro t
  rw [e]
  refine and_congr ((v t).trans ?_) ?_
  · exact ⟨fun ⟨i,z⟩ => ⟨_,i.property,z⟩,fun ⟨_,a,b⟩ => ⟨⟨_,a⟩,b⟩⟩
  · simp only [p,all_ok,imp_ok,some_ok,both_ok,mem_ok,mapGraph_ok h,subF,neg_ok,push,y]
    refine forall_congr' fun n => imp_congr_right fun _ => exists_congr fun l => exists_congr fun s =>
      and_congr_right fun nl => and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (not_congr ?_)))
    exact level_ok h (push s (push l (push n (push t y)))) 4 5 6 1 0 rfl rfl nl

theorem tree_start (b : smallOpen M U M.one) (a : treeNodes M U X) : M.mem M.empty X := by
  refine (a _).mpr ⟨nil_env h _,?_⟩
  intro n nn
  obtain ⟨D,d,J,j⟩ := b _ (h.succ_nat nn)
  obtain ⟨t,t',m⟩ := half_missing h (h.succ_nat nn) j
  exact ⟨_,t,h.succ_nat nn,(h.succ_iff ..).mpr (.inl rfl),t',fun _ e => False.elim (h.empty_spec _ e),
    fun c => m (d t c)⟩

def grows (M : Sets.{u}) (s t : M.obj) := M.sub s t ∧ s ≠ t

theorem tree_serial (a : treeNodes M U X) {t : M.obj} (m : M.mem t X) :
    ∃ s, M.mem s X ∧ grows M t s := by
  obtain ⟨⟨n,nn,b⟩,g⟩ := (a t).mp m
  obtain ⟨x,y,c,d,e⟩ := two_children h b
  have mk (s) (p : M.Map s (M.succ n) M.two) (r : M.sub t s) (u : escapes M U s) :
      M.mem s X ∧ grows M t s := by
    refine ⟨(a s).mpr ⟨⟨_,h.succ_nat nn,p⟩,u⟩,r,?_⟩
    intro eq
    subst s
    exact h.no_loop n (h.fmap b (p.2 n ((h.succ_iff ..).mpr (.inl rfl))).2).1
  by_cases z : escapes M U x
  · exact ⟨x,mk x c ((e x c).mpr (.inl rfl)) z⟩
  refine ⟨y,mk y d ((e y d).mpr (.inr rfl)) ?_⟩
  intro l nl
  obtain ⟨j,hj⟩ := Classical.not_forall.mp z
  have nj := Classical.byContradiction (fun u => hj (fun h' => False.elim (u h')))
  obtain ⟨r,nr,jr,lr⟩ := enlarge h nj nl
  obtain ⟨k,nk,rk,sk⟩ := enlarge h nr (h.succ_nat nn)
  obtain ⟨v,s,nv,kv,w,ts,l'⟩ := g _ nk
  have rk' := Address.lt_trans h nv rk kv
  have split := Address.lt_trans h nv sk kv
  have sub := (ZF.downward h.omega_ord nv).1 _ split
  obtain ⟨u,ru,pr⟩ := Game.continuation h (n := ⟨v,nv⟩) w
  obtain ⟨p,p',q⟩ := Game.initial h ru ⟨_,h.succ_nat nn⟩
  have ps : M.sub p s := sub_of_prefix p' w sub fun _ i => (pr _ (sub _ i)).symm.trans (q _ i)
  have tp : M.sub t p := by
    apply sub_of_prefix b p' (fun _ j' => (h.succ_iff ..).mpr (.inr j'))
    intro i z'
    have cell := (b.2 _ z').2
    exact (h.fmap w (ps _ (p'.2 i ((h.succ_iff ..).mpr (.inr z'))).2)).2.symm.trans
      (h.fmap w (ts _ cell)).2
  rcases (e p p').mp tp with rfl|rfl
  · exact False.elim (hj fun _ => ⟨_,_,nv,Address.lt_trans h nv jr rk',w,ps,l'⟩)
  · exact ⟨_,_,nv,Address.lt_trans h nv lr rk',w,ps,l'⟩
end Brief824.Degree
