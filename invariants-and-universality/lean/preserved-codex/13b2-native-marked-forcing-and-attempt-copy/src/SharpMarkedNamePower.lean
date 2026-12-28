import SharpMarkedNameComprehension
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj} {B : V.obj}

theorem sharp_marked_name_has_bounded_copy (M : Presentation O) (g : Generic O S)
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    {τ σ U R : V.obj} (tc : sharpLiteralConstructible V B τ) (sc : sharpLiteralConstructible V B σ)
    (tu : V.mem τ U) (ut : V.isTrans U) (rr : V.Product U M.carrier R)
    (sub : (extension M g).sub (g.name σ) (g.name τ)) :
    ∃ r, sharpLiteralConstructible V B r ∧ V.sub r R ∧ g.name r = g.name σ := by
  let E := extension M g
  obtain ⟨r,rc,shape,hr⟩ := sharp_marked_actual_separation_name M pc lc tc (V.env σ)
    (fun _ => sc) (.mem 0 1)
  refine ⟨r,rc,?_,?_⟩
  · intro z zr
    obtain ⟨b,p,rfl⟩ := shape z zr
    obtain ⟨q,pq,e⟩ := ((hr b p).mp zr).1
    exact (rr _).mpr ⟨b,p,sharp_name_stock_of_transitive ut p b τ tu ⟨q,pq,e⟩,
      (M.valid p).mpr pq.1,rfl⟩
  · apply E.laws.ext
    intro x
    refine (g.members (show g.Domain from x) r).trans ?_
    constructor
    · rintro ⟨b,p,pg,e,rfl⟩
      have h := ((hr b p).mp e).2
      exact (g.truth (push b (V.env σ)) (.mem 0 1)).mpr ⟨p,pg,h⟩
    · intro h
      obtain ⟨b,p,pg,e,rfl⟩ := (g.members (show g.Domain from x) τ).mp (sub _ h)
      obtain ⟨q,qg,hq⟩ := (g.truth (push b (V.env σ)) (.mem 0 1)).mp h
      obtain ⟨t,tg,tp,tq⟩ := g.directed p pg q qg
      exact ⟨b,t,tg,(hr b t).mpr ⟨⟨p,tp,e⟩,sharpMarkedForces_mono hq tq⟩,rfl⟩

theorem sharp_marked_original_name_image_relative_power (M : Presentation O) (g : Generic O S)
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    {τ : V.obj} (tc : sharpLiteralConstructible V B τ) :
    ∃ π, sharpLiteralConstructible V B π ∧ ∀ y : (extension M g).obj,
      (extension M g).mem y (g.name π) ↔ sharpMarkedGenericImage M g B y ∧
        (extension M g).sub y (g.name τ) := by
  obtain ⟨a,U,oa,hU,tu,_⟩ := sharp_marked_two_members tc tc
  have uc := sharp_marked_stage_is_member oa hU
  have tr := sharp_marked_stage_transitive oa hU
  obtain ⟨R,rc,rR⟩ := sharp_marked_actual_product uc pc
  obtain ⟨W,wc,rW⟩ := sharp_marked_internal_power rc
  let f := Formula.all (.imp (.mem 0 1) (.mem 0 2))
  obtain ⟨π,πc,hπ⟩ := sharp_marked_collect_from_ground_stock M g pc lc wc (V.env τ) (fun _ => tc) f
  refine ⟨π,πc,fun y => (hπ y).trans ?_⟩
  change ((∃ b, V.mem b W ∧ g.name b = y) ∧
    (∀ z, sharpMarkedGenericImage M g B z →
      (extension M g).mem z y → (extension M g).mem z (g.name τ))) ↔ _
  constructor
  · rintro ⟨⟨b,bw,rfl⟩,sub⟩
    have bc := ((rW b).mp bw).1
    have inImg : sharpMarkedGenericImage M g B (g.name b) := ⟨b,bc,rfl⟩
    exact ⟨inImg,fun z h => sub z (sharp_marked_generic_image_transitive M g B inImg h) h⟩
  · rintro ⟨⟨b,bc,rfl⟩,sub⟩
    obtain ⟨d,dc,dr,e⟩ := sharp_marked_name_has_bounded_copy M g pc lc tc bc tu tr rR sub
    exact ⟨⟨d,(rW d).mpr ⟨dc,dr⟩,e⟩,fun z _ h => sub z h⟩


end IU13B2.Dyadic.InternalTree.Loom
