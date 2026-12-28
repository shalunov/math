import TailOutcome1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}

open Palette
open Syntax.LMSW (Square)

theorem count_real (h : V.Equinum (V.power V.omega) V.omegaTwo) : V.CountablePower V.omegaTwo := by
  obtain ⟨F,f⟩ := V.map_space V.omega V.omegaTwo
  refine ⟨F,f,antisymm ?_ (V.constants f)⟩
  obtain ⟨T,d⟩ := V.cartesian V.omega V.omegaTwo
  have i := inf_two V
  have l := product_low d i (sub_bound (inf_sub i)) (V.refl_bound _)
  apply small_sets (omegaInf V) (IU16410.ZFCModel.trans l (sym_bound h)) _ i (IU16410.small_of_equinum h)
  intro t ht
  have m := (f _).mp ht
  refine ⟨?_,graph_size m⟩
  intro z hz
  obtain ⟨j,hj,rfl⟩ := m.1 _ hz
  exact (d _).mpr ⟨_,_,hj,(m.2 _ hj).1,rfl⟩

theorem conjugate {I J : V.obj} (x : V.Product X X A) (y : V.Product Y Y B)
    (i : V.Map I X Y) (j : V.Map J Y X) (m : V.Map f B Y) :
    ∃ F, V.Map F A X ∧ ∀ u v, V.mem u X → V.mem v X →
      val2 V F u v = V.ev J (val2 V f (V.ev I u) (V.ev I v)) := by
  obtain ⟨F,fm,h⟩ := V.func A X
    (fun t => V.ev J (val2 V f (V.ev I (π₀ V t)) (V.ev I (π₁ V t)))) (by cells1634) (by
      intro t ht
      obtain ⟨u,v,hu,hv,rfl⟩ := (x _).mp ht
      rw [π₀_pair,π₁_pair]
      exact ev_mem j (ev_mem m (pair_of y (ev_mem i hu) (ev_mem i hv))))
  refine ⟨_,fm,fun u v hu hv => ?_⟩
  simpa only [π₀_pair,π₁_pair] using h _ (pair_of x hu hv)

theorem second_square (h : V.Equinum X V.omegaTwo) (b : V.Product V.omegaTwo V.omegaTwo B)
    (x : V.Product X X A) (u : Square V.toSets X A D) :
    ∃ F, Universal V B V.omegaTwo F := by
  obtain ⟨I,i,j,t⟩ := h
  obtain ⟨J,l,_,_,e⟩ := IU16410.ZFCModel.inverse i j t
  have ji (x) (hx : V.mem x X) : V.ev J (V.ev I x) = x := by
    rw [ev_map l (ev_mem i hx),ev_map i hx,e _ hx]
  have ij (y) (hy : V.mem y V.omegaTwo) : V.ev I (V.ev J y) = y := by
    obtain ⟨z,hz,rfl⟩ := t _ hy
    rw [←ev_map i hz,ji _ hz]
  obtain ⟨F,fm,a⟩ := conjugate b x l i u.1
  refine ⟨F,fm,?_⟩
  intro f m
  obtain ⟨H,hm,w⟩ := conjugate x b i l m
  obtain ⟨r,s,rm,sm,q⟩ := u.2 H hm
  have code (r) (k : V.Map r X X) :
      ∃ p, V.Map p V.omegaTwo V.omegaTwo ∧ ∀ x, V.mem x V.omegaTwo →
        V.ev J (V.ev p x) = V.app r (V.ev J x) := by
    obtain ⟨p,pm,g⟩ := V.func V.omegaTwo V.omegaTwo
      (fun x => V.ev I (V.ev r (V.ev J x))) (by cells1634)
      (fun _ hx => ev_mem i (ev_mem k (ev_mem l hx)))
    refine ⟨p,pm,fun x hx => ?_⟩
    rw [g _ hx,ji _ (ev_mem k (ev_mem l hx)),ev_map k (ev_mem l hx)]
  obtain ⟨p,pm,y⟩ := code r rm
  obtain ⟨p',pm',y'⟩ := code s sm
  refine ⟨p,p',pm,pm',fun t z ht hz => ?_⟩
  rw [a _ _ (ev_mem pm ht) (ev_mem pm' hz),y _ ht,y' _ hz]
  have d := ev_mem l ht
  have g := ev_mem l hz
  have key : val2 V H (V.ev J t) (V.ev J z) =
      val2 V D (V.app r (V.ev J t)) (V.app s (V.ev J z)) := by
    unfold val2
    rw [ev_map hm (pair_of x d g),ev_map u.1 (pair_of x (rm.2 _ d).1 (sm.2 _ g).1)]
    exact q _ _ d g
  rw [←key,w _ _ d g,ij _ ht,ij _ hz,ij _ (ev_mem m (pair_of b ht hz))]

end IU1636.Relative
