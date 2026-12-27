import IU11122RayTableDecoder

set_option maxHeartbeats 12000000
set_option maxRecDepth 4200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.ProductSpace
open IU11121.Forcing IU11121.Extension
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {X b S c g Q K H R A B L U e t n x y q p i l r z u δ f : V.obj}

variable {ord : Forcing.Order V.toSets} (P : Presentation ord) {G : Set V.obj}
    (gen : Generic ord G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

theorem checked_signed_pool (sq : ∀ q, V.mem q Q ↔ SignedQ V q) :
    ∀ u, (𝓔).mem u (ι Q) ↔ SignedQ 𝓔 u := by
  intro u
  constructor
  · intro m
    obtain ⟨q,mq,rfl⟩ := (old_members P gen Q u).mp m
    exact signedQ_check P gen ((sq _).mp mq)
  intro h
  obtain ⟨q,hq,rfl⟩ := signed_old P gen h
  exact (old_iff P gen _ _).mpr ((sq q).mpr hq)

/-- The checked family lands in the new recipe space. Only its syntax
and the signed rational pool are checked across models. -/
structure CheckedRayTable (X b Q g K H R A B : V.obj)
    (X' b' K' H' R' t' B' : (𝓔).obj) : Prop where
  pool : ∀ u, (𝓔).mem u (ι Q) ↔ SignedQ 𝓔 u
  book : OpenBook 𝓔 X' b' K' H'
  evaluator : RecipeEvaluator 𝓔 X' b' K' H' R' t'
  inclusion : (𝓔).sub (ι R) R'
  family : (𝓔).Map (ι A) (ι Q) R'
  code : ∀ q, V.mem q Q → (𝓔).app (ι A) (ι q) = ι (V.app A q)
  events : (𝓔).Map B' (ι Q) b'
  value : ∀ u, (𝓔).mem u (ι Q) → (𝓔).app B' u = (𝓔).app t' ((𝓔).app (ι A) u)
  run : ∀ u, (𝓔).mem u (ι Q) →
    ∃ L', OpenRecipeRun 𝓔 X' b' K' H' ((𝓔).app (ι A) u) L' ((𝓔).app B' u)
  trace : ∀ q, V.mem q Q → ∃ L L',
    OpenRecipeTrace P gen X b K H (V.app A q) L (V.app B q) X' b' K' H' L' ((𝓔).app B' (ι q))
  old : ∀ q, V.mem q Q → ∀ x, V.mem x X →
    ((𝓔).mem (ι x) ((𝓔).app B' (ι q)) ↔ V.mem q (V.app g x))

theorem checked_ray_table {X' b' : (𝓔).obj}
    (hx : ∀ x, V.mem x X ↔ SignedCut V x) (rb : Rays V X b)
    (hx' : ∀ y, (𝓔).mem y X' ↔ SignedCut 𝓔 y) (rb' : Rays 𝓔 X' b')
    (sq : ∀ q, V.mem q Q ↔ SignedQ V q)
    (gr : GroundRayRecipes V X b S c Q g K H e R A t B) :
    ∃ K' H' R' t' B', CheckedRayTable P gen X b Q g K H R A B X' b' K' H' R' t' B' := by
  obtain ⟨K',H',book⟩ := open_book rb'
  obtain ⟨R',space⟩ := recipe_space 𝓔 K'
  obtain ⟨t',ev⟩ := recipe_evaluator rb' book space
  have inc : (𝓔).sub (ι R) R' := by
    intro a ma
    obtain ⟨p,mp,rfl⟩ := (old_members P gen R a).mp ma
    have mp' := check_open_recipe P gen gr.book.1 book.1 ((gr.evaluator.space _).mp mp)
    exact (space _).mpr mp'.1
  have checked := check_map P gen gr.family
  have mc : (𝓔).Map (ι A) (ι Q) R' :=
    ⟨checked.1,fun u mu => ⟨inc _ (checked.2 u mu).1,(checked.2 u mu).2⟩⟩
  have code (q) (mq : V.mem q Q) : (𝓔).app (ι A) (ι q) = ι (V.app A q) :=
    check_app P gen gr.family mq
  obtain ⟨B',mb,read⟩ := compose_internal mc ev.graph
  have runs (u) (mu : (𝓔).mem u (ι Q)) :
      ∃ L', OpenRecipeRun 𝓔 X' b' K' H' ((𝓔).app (ι A) u) L' ((𝓔).app B' u) := by
    rw [read u mu]
    exact ev.run _ (mc.2 _ mu).1
  have traces (q) (mq : V.mem q Q) : ∃ L L',
      OpenRecipeTrace P gen X b K H (V.app A q) L (V.app B q)
        X' b' K' H' L' ((𝓔).app B' (ι q)) := by
    have mp := (gr.evaluator.space _).mp (gr.family.2 q mq).1
    obtain ⟨L,W,L',W',tr⟩ := supplied_open_book_trace P gen hx rb hx' rb' gr.book book mp
    obtain ⟨_,oldRun⟩ := gr.run q mq
    obtain ⟨_,newRun⟩ := runs (ι q) ((old_iff P gen _ _).mpr mq)
    rw [code q mq] at newRun
    have eq := (recipe_result_unique tr.ground.events tr.ground.union oldRun.events oldRun.union).2
    have eq' := (recipe_result_unique tr.fresh.events tr.fresh.union newRun.events newRun.union).2
    subst W
    subst W'
    exact ⟨L,L',tr⟩
  refine ⟨K',H',R',t',B',checked_signed_pool P gen sq,book,ev,inc,mc,code,mb,read,runs,traces,?_⟩
  intro q mq x mx
  obtain ⟨_,_,tr⟩ := traces q mq
  exact (tr.trace x mx).trans ((gr.exactRay q mq x).trans (and_iff_right mx))

end
end IU11122
