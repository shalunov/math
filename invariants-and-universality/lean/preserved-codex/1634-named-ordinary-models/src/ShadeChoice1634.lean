import PositiveShade1634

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

def Solo (A r K z : ZFSet.{u}) :=
  ∀ i x y j x' y', Paint A i x K → Paint r i y z → Paint A j x' K → Paint r j y' z → i = j

theorem stamp_unique (h : Injects (prod b b) b F) (m : Column C J F A q K)
    (l : Paint A i x K) (n : Paint A i y K) : x = y :=
  Stamped.source h (m.permits _ _ l).1 (m.permits _ _ n).1

theorem Offered.choose (h : Offered P J i x y w p) :
    EitherSign P J i x y w p True ∨ EitherSign P J i x y w p False :=
  h.imp (fun a => ⟨fun _ => a,fun n => (n trivial).elim⟩) (fun b => ⟨False.elim,fun _ => b⟩)

include B s in
theorem solo_choice (h : GView C q d e r) (m : Column C J F A q K)
    (l : Resolved P J A r (GData q d e r)) (u : Resolved P J r A (GData q d e r))
    (a : Solo A r K z) :
    CanShade P J A K q d e r z True ∨ CanShade P J A K q d e r z False := by
  by_cases t : ∃ i x y, Paint A i x K ∧ Paint r i y z
  · obtain ⟨i,x,y,j,k⟩ := t
    have all {v : Prop} (edge : CrossSign P J i x y K z (Front M i q d e r) v) :
        CanShade P J A K q d e r z v := by
      intro i' x' y' f g
      obtain rfl := a _ _ _ _ _ _ j k f g
      obtain rfl := stamp_unique s.inject m j f
      obtain rfl := Stamped.source s.inject ((h.admits B s k).paint).2.2.1
        ((h.admits B s g).paint).2.2.1
      exact edge
    by_cases b : x ∈ y
    · have sign := (prior_sign_iff.mp (l _ _ _ _ _ j k b)).choose
      exact sign.imp (fun w => all ⟨fun _ => w,fun e => (mem_asymm b e).elim⟩)
        (fun w => all ⟨fun _ => w,fun e => (mem_asymm b e).elim⟩)
    by_cases c : y ∈ x
    · have sign := (prior_sign_iff.mp (u _ _ _ _ _ k j c)).choose
      exact sign.imp (fun w => all ⟨fun e => (b e).elim,fun _ => w⟩)
        (fun w => all ⟨fun e => (b e).elim,fun _ => w⟩)
    exact .inl (all ⟨fun e => (b e).elim,fun e => (c e).elim⟩)
  exact .inl (fun i x y l w => (t ⟨i,x,y,l,w⟩).elim)

theorem CanShade.iff {l k : Prop} (h : CanShade P J A K q d e r z l) (g : k ↔ l) :
    CanShade P J A K q d e r z k :=
  fun _ _ _ a b => ⟨fun m => ((h _ _ _ a b).1 m).iff g,fun m => ((h _ _ _ a b).2 m).iff g⟩


include B v s in
theorem choose_shading (h : GView C q d e r) (m : Column C J F A q K)
    (l : Resolved P J A r (GData q d e r)) (u : Resolved P J r A (GData q d e r))
    (kb : K ∈ b) (dm : D ∈ M) (ym : Y ∈ M) (sub : Y ⊆ D)
    (fixed : ∀ z ∈ d, z ∈ D → CanShade P J A K q d e r z (z ∈ Y))
    (free : ∀ z ∈ d, z ∉ D → Solo A r K z) :
    ∃ W ∈ M, W ⊆ d ∧ Shading P J A K q d e r W ∧ ∀ z ∈ d, z ∈ D → (z ∈ W ↔ z ∈ Y) := by
  let W := ZFSet.sep (fun z => z ∈ Y ∨ (z ∉ D ∧
    CanLink M b c (EarlyRow P J X true) A K (GData q d e r) r z)) d
  have eq (z) (a : z ∈ d) (k : z ∈ D) : z ∈ W ↔ z ∈ Y :=
    ⟨fun t => (mem_sep.mp t).2.resolve_right (fun r => r.1 k),fun y => mem_sep.mpr ⟨a,.inl y⟩⟩
  refine ⟨W,shade_internal B v s h m.support kb ym dm,fun _ l => (mem_sep.mp l).1,?_,eq⟩
  intro i x y z a k
  have zd := ((h.admits B s k).paint).2.1
  by_cases z' : z ∈ D
  · exact ((fixed z zd z').iff (eq z zd z')) i x y a k
  have link := can_link_iff B v s h m.support kb zd
  have g := solo_choice B s h m l u (free z zd z')
  by_cases b : z ∈ W
  · have f := ((mem_sep.mp b).2.resolve_left (fun y => z' (sub y))).2
    exact ((link.mp f).iff (iff_true_intro b)) i x y a k
  have f := g.resolve_left (fun r => b (mem_sep.mpr ⟨zd,.inr ⟨z',link.mpr r⟩⟩))
  exact (f.iff (iff_false_intro b)) i x y a k

end IU1634.Internal
