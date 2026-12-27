import BoundedAnswers1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Canonical
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

variable {n P ord old arg : S.{u}} {keys : List S.{u}}

theorem forwardGraph (q : OrderGraph n P ord) (fn : SetFunction n K arg)
    (h : Reindexed n P K ord old arg) : Graph n K arg (alongList P ord old) := by
  refine ⟨fn,fun i hi b hb => ⟨fun u => ?_,?_⟩⟩
  · obtain ⟨l,hl,g⟩ := (q.1.1.2 _ hi).1
    exact ⟨l,hl,g,(h i hi l hl g b hb).mpr u⟩
  rintro ⟨_,hl,g,u⟩
  exact (h _ hi _ hl g b hb).mp u

structure Arguments (V n P K ord source target f : S.{u}) : Prop where
  sourceIn : source ∈ V
  targetIn : target ∈ V
  sourceSpec : FullFunctions V P K source
  targetSpec : FullFunctions V n K target
  inside : f ∈ V
  bij : OrderGraph source target f
  read : ∀ t ∈ source, ∀ arg ∈ target,
    pairSet t arg ∈ f ↔ Reindexed n P K ord t arg

theorem arguments (c : Frame V m) (D₀ : DomainsOn V O Θ K)
    (q : Positions V N n P ord keys) (ho : O ∈ V) (hp : P ∈ V) (hk : K ∈ V)
    (hs : J ∈ V) (space : FullFunctions V P K J) :
    ∃ target f, Arguments V n P K ord J target f ∧
      ∀ a, a ∈ target ↔ pairSet n a ∈ D₀.args := by
  have hn := (PSet.Mem.congr_left q.size).mpr (N.mem _)
  have hnv := c.down ho hn
  obtain ⟨Z,hz,slice⟩ := sectionIn c D₀.argBox.graphsIn D₀.argsIn D₀.argRows hnv
  have full : FullFunctions V n K Z := by
    intro a ha
    rw [slice,D₀.arg,and_iff_right hn,and_iff_right ha]
  have ft (t) (ht : t ∈ J) := (space _ (c.down hs ht)).mp ht
  have fg (a) (ha : a ∈ Z) := (full _ (c.down hz ha)).mp ha
  have d : Relation c (Reindexed n P K ord) := fun u w =>
    reindexedD (con c hnv) (con c hp) (con c hk) (con c q.inside) u w
  have maps : MapsTo J Z (Reindexed n P K ord) := by
    intro t ht
    obtain ⟨a,ha,g,p⟩ := toCanonical c hnv hp hk q (c.down hs ht) (ft _ ht)
    exact ⟨⟨a,(full a ha).mpr g,p⟩,fun _ u _ v r s =>
      graphEq (forwardGraph q.order (fg _ u) r) (forwardGraph q.order (fg _ v) s)⟩
  obtain ⟨f,hf,fn,r⟩ := d.graph hs hz maps
  refine ⟨_,_,⟨hs,hz,space,full,hf,⟨⟨fn,?_⟩,?_⟩,r⟩,slice⟩
  · intro a ha t ht w hw u v
    exact graphEq (backGraph q.order (ft _ ht) ((r _ ht _ ha).mp u))
      (backGraph q.order (ft _ hw) ((r _ hw _ ha).mp v))
  intro a ha
  obtain ⟨t,ht,g,p⟩ := fromCanonical c hnv hp hk q (c.down hz ha) (fg _ ha)
  have hu := (space _ ht).mpr g
  exact ⟨_,hu,(r _ hu _ ha).mpr p⟩

end IU1795.Ordinary.Canonical
end
