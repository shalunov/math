import RosterRelations1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Normalize
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Rl J L W Y : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}

variable {h a b i j : S.{u}} {d : Row.{u}}

/-- Bound all four coordinates before separating on the double product. -/
theorem collectMult (c : Frame V m) (l : Listed V K J L W Y) :
    ∃ f ∈ V, ∀ h x y z, pairSet (pairSet h x) (pairSet y z) ∈ f ↔
      h ∈ J ∧ x ∈ Y ∧ y ∈ Y ∧ z ∈ Y ∧ multAt V L h x y z := by
  obtain ⟨s,hs,sp⟩ := c.prod l.domain l.bound
  obtain ⟨t,ht,tp⟩ := c.prod l.bound l.bound
  let r (a b : S.{u}) := ∃ h ∈ J, ∃ x ∈ Y, ∃ y ∈ Y, ∃ z ∈ Y,
    a.Equiv (pairSet h x) ∧ b.Equiv (pairSet y z) ∧ multAt V L h x y z
  have dr : Relation c r := fun a b =>
    (con c l.domain).some ((con c l.bound).some ((con c l.bound).some ((con c l.bound).some
      ((a.wk.wk.wk.wk.eq ((var c).wk.wk.wk.pair (var c).wk.wk)).and
       ((b.wk.wk.wk.wk.eq ((var c).wk.pair (var c))).and
         (multD l.graph (var c).wk.wk.wk (var c).wk.wk (var c).wk (var c)))))))
  obtain ⟨f,hf,fm⟩ := dr.collect hs ht
  refine ⟨f,hf,fun h x y z => ?_⟩
  rw [memberPair fm,prodPair sp,prodPair tp]
  constructor
  · rintro ⟨⟨hh,hx⟩,⟨hy,hz⟩,_,_,_,_,_,_,_,_,g,k,μ,hm,read,edge⟩
    obtain ⟨eh,ex⟩ := groundPair_inj g
    obtain ⟨ey,ez⟩ := groundPair_inj k
    exact ⟨hh,hx,hy,hz,μ,hm,(Relation.congr (fieldD c l.graph [true,false,false]) (c.down l.domain hh) hm eh (.refl _)).mpr read,
      (PSet.Mem.congr_left (pairSet_congr (pairSet_congr ex ey) ez)).mpr edge⟩
  rintro ⟨hh,hx,hy,hz,q⟩
  exact ⟨⟨hh,hx⟩,⟨hy,hz⟩,_,hh,_,hx,_,hy,_,hz,.refl _,.refl _,q⟩

theorem collectOpen (c : Frame V m) (l : Listed V K J L W Y) (hk : K ∈ V) :
    ∃ f ∈ V, ∀ h i x, pairSet (pairSet h i) x ∈ f ↔
      h ∈ J ∧ i ∈ K ∧ x ∈ Y ∧ openAt V L h i x := by
  obtain ⟨s,hs,sp⟩ := c.prod l.domain hk
  let r (a x : S.{u}) := ∃ h ∈ J, ∃ i ∈ K, a.Equiv (pairSet h i) ∧ openAt V L h i x
  have dr : Relation c r := fun a b =>
    (con c l.domain).some ((con c hk).some ((a.wk.wk.eq ((var c).wk.pair (var c))).and
      (openD l.graph (var c).wk (var c) b.wk.wk)))
  obtain ⟨f,hf,fm⟩ := dr.collect hs l.bound
  refine ⟨f,hf,fun h i x => ?_⟩
  rw [memberPair fm,prodPair sp]
  constructor
  · rintro ⟨⟨hh,hi⟩,hx,_,_,_,_,g,β,hb,read,U,hu,edge,u⟩
    obtain ⟨eh,ei⟩ := groundPair_inj g
    exact ⟨hh,hi,hx,β,hb,(Relation.congr (fieldD c l.graph [true,true,true,true]) (c.down l.domain hh) hb eh (.refl _)).mpr read,
      U,hu,(PSet.Mem.congr_left (pairSet_congr ei (.refl _))).mpr edge,u⟩
  rintro ⟨hh,hi,hx,q⟩
  exact ⟨⟨hh,hi⟩,hx,_,hh,_,hi,.refl _,q⟩

structure ExactDiagram (J K L Y : S.{u}) (H : Hosts V) : Prop where
  pool : ∀ x, x ∈ H.pool ↔ x ∈ Y ∧ ∃ h ∈ J, carrierAt V L h x
  rows : ∀ h x, H.pt h x ↔ h ∈ J ∧ x ∈ Y ∧ carrierAt V L h x
  units : ∀ h x, H.one h x ↔ h ∈ J ∧ x ∈ Y ∧ fieldAt V L [false,true] h x
  products : ∀ h x y z, H.mul h x y z ↔ h ∈ J ∧ x ∈ Y ∧ y ∈ Y ∧ z ∈ Y ∧ multAt V L h x y z
  basis : ∀ h i x, H.basic h i x ↔ h ∈ J ∧ i ∈ K ∧ x ∈ Y ∧ openAt V L h i x

theorem normalize (c : Frame V m) (l : Listed V K J L W Y) (hk : K ∈ V) :
    ∃ H : Hosts V, ExactDiagram J K L Y H := by
  obtain ⟨p,hp,pp⟩ := separate c l.bound (fun x => ∃ h ∈ J, carrierAt V L h x)
    ((con c l.domain).some (carrierD c l.graph (var c) (var c).wk))
  obtain ⟨r,hr,pr⟩ := Relation.collect (carrierD c l.graph) l.domain l.bound
  obtain ⟨u,hu,pu⟩ := Relation.collect (fieldD c l.graph [false,true]) l.domain l.bound
  obtain ⟨f,hf,pf⟩ := collectMult c l
  obtain ⟨b,hb,pb⟩ := collectOpen c l hk
  exact ⟨⟨p,r,u,f,b,hp,hr,hu,hf,hb⟩,pp,fun _ _ => memberPair pr,fun _ _ => memberPair pu,pf,pb⟩

end IU1795.Ordinary.Normalize
end
