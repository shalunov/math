import PermJoinPermutation
import PermJoinIntegral
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
open IU16410 Classical
noncomputable section
universe u
namespace IU874.PermJoin
variable {M : Sets.{u}} (z : ZF M)
variable {C I J a b G H U K L δ F Q X Y P W R S Z E d f : M.obj}
variable {x y g h q r w o p t : M.obj}

variable {V₀ k : M.obj}

include z
theorem shift_budget (hc : maps M M.omega M.two C) (hi : KF M I)
    (ag : action M C I a G) (hg : M.mem g G)
    (hx : maps M I C X) (hf : M.Map f X X)
    (shift : ∀ x, M.mem x X → Reindex M I g x (M.app f x))
    (pre : ∀ x, M.mem x X → (M.mem x V₀ ↔ M.mem (M.app f x) U))
    (hu : Budget M C I U k) : Budget M C I V₀ k := by
  obtain ⟨h,hh,inv,rev⟩ := z.action_inverse hi ag hg
  obtain ⟨gm,_,go,_⟩ := ag.2.2 _ hg
  refine (z.dyadic_bound hc I V₀ k).mpr ?_
  intro n m B W D A l kd ht
  obtain ⟨B',W',l'⟩ := z.level_exists hc I U m
  obtain ⟨E,he,hw⟩ := l.1
  obtain ⟨E',he',hw'⟩ := l'.1
  have a' := z.maps_unique he he'
  subst E'
  have u := z.maps_unique hw hw'
  subst W'
  obtain ⟨A',ht'⟩ := z.prod_exists B' D
  have c := (z.dyadic_bound hc _ _ _).mp hu _ m _ _ _ _ l' kd ht'
  obtain ⟨v,vm,vi,q⟩ := row_shift z gm go hw
  have sb : M.sub B W := fun _ t => ((l.2 _).mp t).1
  have e (w) (t : M.mem w B) : M.mem (M.app v w) B' :=
    (l'.2 _).mpr ⟨(vm.2 _ (sb _ t)).1,
      shift_contains z (ag.2.2 _ hh).1 inv rev gm hx hf shift pre
        (q _ (sb _ t)) ((l.2 _).mp t).2⟩
  obtain ⟨v',m',e'⟩ := z.restrict vm sb e
  refine lift_bound z ht ht' m' ?_ c
  intro x y p t w
  rw [e' _ p,e' _ t] at w
  exact vi _ _ (sb _ p) (sb _ t) w

/-- Reindexing preserves the actual completed predicate at arbitrary internally
finite arity, using injections between whole cut budgets at every depth. -/
theorem reindex_ae (hc : maps M M.omega M.two C) (hi : KF M I)
    (ag : action M C I a G) (hg : M.mem g G)
    {P Q : M.obj → Prop}
    (p : AE M C I P)
    (imp : ∀ u v, M.Map u I C → M.Map v I C → Reindex M I g u v → P v → Q u) :
    AE M C I Q := by
  obtain ⟨gm,_,go,_⟩ := ag.2.2 _ hg
  obtain ⟨X,hx⟩ := z.maps_exists I C
  obtain ⟨f,hf,_,shift⟩ := row_shift z gm go hx
  intro k m
  obtain ⟨U,hu,bud,s⟩ := p _ m
  obtain ⟨D,sd,t⟩ := z.preimage hf U
  refine ⟨D,shift_open gm hx hf shift hu sd t,shift_budget z hc hi ag hg hx hf shift t bud,?_⟩
  intro w wm nw
  have n := (hx _).mpr wm
  have v := (hx _).mp (hf.2 _ n).1
  exact imp _ _ wm v (shift _ n) (s _ v (fun h => nw ((t _ n).mpr h)))

theorem shift_draw (hc : maps M M.omega M.two C) (dd : doubling M d)
    (ml : MachineLaws M C d) (ag : action M C I a G) (hg : M.mem g G)
    {v u : M.obj} (vm : M.Map v I C) (e : Reindex M I g v u)
    (xv : Draw M C d I a v x) :
    ∃ y, Draw M C d I a u y ∧ Reindex M I g x y := by
  obtain ⟨gm,_,_,eq,_⟩ := ag.2.2 _ hg
  obtain ⟨y,ym,p⟩ := z.compose gm xv.1.1
  refine ⟨y,⟨⟨ym,?_⟩,?_⟩,p⟩
  · intro i n
    rw [p i n]
    exact xv.1.2 _ (gm.2 _ n).1
  intro i n
  have gi := (gm.2 _ n).1
  obtain ⟨w,jw,mw⟩ := xv.2 _ gi
  obtain ⟨b',bc,q⟩ := xv.1.2 _ gi
  have a₁ := (ag.1.2 _ n).1
  have a₂ := (ag.1.2 _ gi).1
  have c := (vm.2 _ gi).1
  obtain ⟨t,jt⟩ := z.join_exists hc dd a₁ c
  rw [p _ n,e _ n]
  refine ⟨t,jt,(q _).mpr ⟨jt.1,?_,?_⟩⟩
  · have r := (ml.pair a₁ c jt _ jt.1).mp (ml.refl _ jt.1)
    have h := (ml.pair a₂ c jw _ jt.1).mpr ⟨ml.trans a₂ a₁ jt.1 (eq i n).2 r.1,r.2⟩
    exact ml.trans bc jw.1 jt.1 ((q _).mp mw).2.1 h
  · have r := (ml.pair a₂ c jw _ jw.1).mp (ml.refl _ jw.1)
    have h := (ml.pair a₁ c jt _ jw.1).mpr ⟨ml.trans a₁ a₂ jw.1 (eq i n).1 r.1,r.2⟩
    exact ml.trans jt.1 jw.1 bc h ((q _).mp mw).2.2
end IU874.PermJoin
