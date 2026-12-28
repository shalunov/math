import SharpMarkedNamePower
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 15000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj} {B : V.obj}

theorem sharp_marked_name_image_empty (M : Presentation O) (g : Generic O S) :
    sharpMarkedGenericImage M g B (extension M g).empty := by
  let z := (SharpMarkedDomain.empty V B).property
  refine ⟨V.empty,z,?_⟩
  apply (extension M g).laws.ext
  intro a
  exact ⟨fun h => by
      obtain ⟨b,p,_,e,_⟩ := (g.members (show g.Domain from a) V.empty).mp h
      exact (V.laws.empty_spec _ e).elim,
    fun h => ((extension M g).laws.empty_spec _ h).elim⟩

theorem sharp_marked_name_image_pair (M : Presentation O) (g : Generic O S)
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    {x y : (extension M g).obj} (xc : sharpMarkedGenericImage M g B x)
    (yc : sharpMarkedGenericImage M g B y) :
    sharpMarkedGenericImage M g B ((extension M g).pair x y) := by
  obtain ⟨τ,tc,rfl⟩ := xc
  obtain ⟨σ,sc,rfl⟩ := yc
  obtain ⟨ρ,ρc,hρ⟩ := sharp_marked_collect_from_ground_stock M g pc lc (sharp_marked_pair tc sc)
    (V.env τ) (fun _ => tc) (.eq 0 0)
  refine ⟨ρ,ρc,(extension M g).laws.ext _ _ fun a => (hρ a).trans
    ⟨?_,?_⟩⟩
  · rintro ⟨⟨b,br,eq⟩,_⟩
    exact ((extension M g).laws.pair_spec _ _ _).mpr
      (((V.laws.pair_spec _ _ _).mp br).elim (fun e => .inl (eq.symm.trans (congrArg g.name e)))
        (fun e => .inr (eq.symm.trans (congrArg g.name e))))
  · intro h
    rcases ((extension M g).laws.pair_spec _ _ _).mp h with l|r
    · exact ⟨⟨τ,(V.laws.pair_spec _ _ _).mpr (.inl rfl),l.symm⟩,rfl⟩
    · exact ⟨⟨σ,(V.laws.pair_spec _ _ _).mpr (.inr rfl),r.symm⟩,rfl⟩

theorem sharp_sat_exist_class {X : Type} (r : X → X → Prop) (C : X → Prop)
    (s : Nat → X) (f : Formula) :
    sharpClassSat r C s (sharpFEx f) ↔ ∃ x, C x ∧ sharpClassSat r C (push x s) f := by
  change (¬ ∀ x, C x → ¬ sharpClassSat r C (push x s) f) ↔ _
  classical
  exact ⟨fun h => Classical.byContradiction (fun no => h (fun x xc xx => no ⟨x,xc,xx⟩)),
    fun ⟨x,xc,xx⟩ h => h x xc xx⟩

theorem sharp_sat_and_class {X : Type} (r : X → X → Prop) (C : X → Prop)
    (s : Nat → X) (a b : Formula) :
    sharpClassSat r C s (sharpFAnd a b) ↔ sharpClassSat r C s a ∧ sharpClassSat r C s b := by
  change (¬ (sharpClassSat r C s a → ¬ sharpClassSat r C s b)) ↔ _
  classical
  exact ⟨fun h => ⟨Classical.byContradiction fun na => h (fun ha => (na ha).elim),
    Classical.byContradiction fun nb => h (fun _ => nb)⟩,fun ⟨ha,hb⟩ h => h ha hb⟩

def sharpFDoubleMember : Formula := sharpFEx (sharpFAnd (.mem 0 2) (.mem 1 0))

theorem sharp_marked_name_image_union (M : Presentation O) (g : Generic O S)
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    {x : (extension M g).obj} (xc : sharpMarkedGenericImage M g B x) :
    sharpMarkedGenericImage M g B ((extension M g).sUnion x) := by
  obtain ⟨τ,tc,rfl⟩ := xc
  obtain ⟨a,U,oa,hu,tu,_⟩ := sharp_marked_two_members tc tc
  have uc := sharp_marked_stage_is_member oa hu
  have tr := sharp_marked_stage_transitive oa hu
  have stock := sharp_name_stock_of_transitive (O := O) tr
  obtain ⟨ρ,ρc,hρ⟩ := sharp_marked_collect_from_ground_stock M g pc lc uc (V.env τ)
    (fun _ => tc) sharpFDoubleMember
  refine ⟨ρ,ρc,(extension M g).laws.ext _ _ fun z => (hρ z).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,h⟩
    obtain ⟨y,_,j⟩ := (sharp_sat_exist_class _ _ _ _).mp h
    obtain ⟨mem,yz⟩ := (sharp_sat_and_class _ _ _ _ _).mp j
    exact ((extension M g).laws.union_spec _ _).mpr ⟨y,mem,yz⟩
  · intro h
    obtain ⟨y,yx,zy⟩ := ((extension M g).laws.union_spec _ _).mp h
    obtain ⟨b,p,pg,e,rfl⟩ := (g.members (show g.Domain from y) τ).mp yx
    obtain ⟨c,q,qg,d,eq⟩ := (g.members (show g.Domain from z) b).mp zy
    have bu := stock p b τ tu ⟨p,⟨g.valid p pg,g.valid p pg,O.refl p (g.valid p pg)⟩,e⟩
    have cu := stock q c b bu ⟨q,⟨g.valid q qg,g.valid q qg,O.refl q (g.valid q qg)⟩,d⟩
    refine ⟨⟨c,cu,eq⟩,(sharp_sat_exist_class _ _ _ _).mpr ⟨g.name b,⟨b,
      sharp_literal_constructible_transitive V B _ _ uc bu,rfl⟩,?_⟩⟩
    exact (sharp_sat_and_class _ _ _ _ _).mpr ⟨yx,zy⟩

end IU13B2.Dyadic.InternalTree.Loom
