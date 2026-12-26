import Play843
import IU844Syntax
open IU823FO IU16410 FirstOrder FirstOrder.Language
noncomputable section
namespace IU843FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1700000
set_option maxRecDepth 4000

scoped instance membership844 (M : Model.{u}) : IU844.L.Structure M.obj := membership842 M

theorem predD {α : Type} {Γ : Type u} {A : Ctx M Γ}
    {P : (α → M.obj) → Prop} (d : IU844.PredD P) (v : Γ → α → M.obj)
    (hv : ∀ i, V A (fun x => v x i)) : D A (fun x => P (v x)) := by
  obtain ⟨φ,e⟩ := Set.definable_iff_exists_formula_sum.mp d
  have he (x : Γ) : P (v x) ↔ φ.Realize (Sum.elim Subtype.val (v x)) :=
    Set.ext_iff.mp e (v x)
  simp only [he]
  apply formulaD φ (fun a => Sum.elim Subtype.val (v a)) (fun _ => ![])
  · rintro (a|i)
    · exact V.const _
    · exact hv _
  · exact fun i => Fin.elim0 i

theorem sameOmega (M : Model.{u}) : IU844.Omega M.omega := by
  refine ⟨⟨⟨M.empty,M.empty_spec,M.infinity.1.1⟩,fun x hx =>
    ⟨M.succ x,succ842 x,M.infinity.1.2 x hx⟩⟩,?_⟩
  rintro a ⟨⟨z,ez,za⟩,hs⟩
  have e : z = M.empty := M.ext _ _ (fun x => iff_of_false (ez x) (M.empty_spec x))
  subst z
  apply M.infinity.2
  refine ⟨za,?_⟩
  intro x hx
  obtain ⟨y,s,hy⟩ := hs x hx
  exact (show y = M.succ x from M.ext _ _ fun t => (s t).trans (succ842 x t).symm) ▸ hy

theorem host (M : Model.{u}) : IU844.ZF M.obj := by
  refine ⟨M.ext,⟨M.empty,M.empty_spec⟩,fun a b => ⟨_,M.pair_spec a b⟩,
    fun a => ⟨_,M.union_spec a⟩,fun a => ⟨_,M.power_spec a⟩,
    ⟨_,(sameOmega M).1⟩,?_,?_,?_⟩
  · rintro a ⟨x,hx⟩
    exact M.foundation a (fun h => M.empty_spec x (h ▸ hx))
  · intro P d a
    exact sep a (predD (P:=fun v : Fin 1 → M.obj => v 0 ∈ P) d (fun t _ => t)
      (fun _ => V.root M))
  intro R d a h
  let r := fun x y : M.obj => (x,y) ∈ R
  have dd : D (base M).up (fun a => r a.1 a.2) := by
    apply predD (A:=(base M).up) (P:=fun v : Fin 2 → M.obj => (v 0,v 1) ∈ R) d (fun t => ![t.1,t.2])
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (V.root M).up
    rw [Subsingleton.elim j 0]
    exact V.last _
  obtain ⟨b,hb⟩ := IU823FO.replace a (V.pick (r:=r) (V.const (A:=base M) M.empty) dd)
  refine ⟨b,fun y => (hb y).trans (exists_congr fun x => and_congr_right fun hx => ?_)⟩
  obtain ⟨z,hz,u⟩ := h x hx
  rw [pick_spec (p:=r x) hz u]
  exact ⟨fun e => e.symm ▸ hz,fun e => u _ e⟩

theorem maps844 {X Y q : M.obj} (hq : Maps M X Y q) : IU844.Maps q X Y := by
  have fq := (maps842 _ _ _).mpr hq
  refine ⟨⟨?_,fq.2⟩,fun _ _ _ a => (fq.typed a).2⟩
  intro t ht
  obtain ⟨x,y,hx,_,o⟩ := fq.1 t ht
  exact ⟨x,y,hx,o⟩

end IU843FO
