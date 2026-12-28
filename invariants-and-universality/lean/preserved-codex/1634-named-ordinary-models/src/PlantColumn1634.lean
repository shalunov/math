import PlantRule1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t i x y z w q d e r p f g u J F X A D O H K Y : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

include B s in
theorem GView.banned (h : GView C q d e r) (b : BlockedAt r i z) : z ∈ d := by
  rcases h.admits B s b with ⟨_,m,u⟩|⟨_,_,_,_,u,_⟩
  · exact (pair_inj.mp u).2.symm ▸ m
  exact (image_ne_ban u.symm).elim

include B v s in
theorem GView.plant (h : GView C q d e r) (k : Column C J F A q K)
    (kb : K ∈ b) (n : K ∉ d) (ym : Y ∈ M) (ys : Y ⊆ d)
    (m : Shading P J A K q d e r Y) :
    GView C q (insert K d) (Star K Y e) (r ∪ A) := by
  have km := B.transitive v.second.1 kb
  have dm := insert_in B.space km h.dom
  have em := star_in B km ym h.edges
  have u := h.entries.merge B v k.support
  have ed := star_old (Y := Y) (e := e) n
  have a : r ⊆ r ∪ A := fun _ t => mem_union.mpr (.inl t)
  have l := P.locked.refl ⟨_,h.base⟩
  have t : K ∈ insert K d := mem_insert _ _
  have old {i x z} (o : Paint r i x z) : z ∈ d := ((h.admits B s o).paint).2.1
  refine s.build B v h.base dm em (h.graph.star B v kb ys) u ?_ ?_
  · intro i x c
    exact (mem_union.mp c).elim (fun b => (h.admits B s b).lower l ed.1)
      (fun b => k.allowed b t)
  intro i x y b c
  have im := (B.unpair (B.transitive u.1 b)).1
  rcases mem_union.mp b with b|b <;> rcases mem_union.mp c with c|c
  · exact (h.pair_rule B v.second.1 v.third.1 s.raw s.edges b c).lower B l ed
      (trunc_mono M i a) dm em (trunc_in B im u.1)
  · rintro x z rfl
    refine ⟨?_,?_⟩
    · rintro rfl
      have w := (k.lands _ _ c).unique (y := z) (.inr rfl)
      exact n (w.symm ▸ old b)
    rintro y w rfl o
    obtain rfl := k.target c
    exact ⟨ed.1 (old b),t,(((m i y x z c b).2 o).star B h im dm em u.1 ed a).iff
      (star_row h.graph n (old b)).2⟩
  · rintro x z rfl
    obtain rfl := k.target b
    refine ⟨?_,?_⟩
    · rintro rfl
      exact n (h.banned B s c)
    rintro y w rfl o
    exact ⟨t,ed.1 (old c),(((m i x y w b c).1 o).star B h im dm em u.1 ed a).iff
      (star_row h.graph n (old c)).1⟩
  rintro x z rfl
  obtain rfl := k.target b
  refine ⟨fun e => k.clear i x b (by subst y; exact c),?_⟩
  rintro y w rfl o
  obtain rfl := k.target c
  have eq := Stamped.source s.inject (k.permits _ _ b).1 (k.permits _ _ c).1
  exact (mem_irrefl _ (eq ▸ o)).elim

end IU1634.Internal
