import CollapsedFunctions1794

/-! Exact index domains in the quotient, including all shorter ordinals.
The extra singleton in the public list key does not change its size. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

variable {τ : Ordinal.{u}}

theorem check_inj {x y : PSet.{u}} (h : Same G (check x) (check y)) : x.Equiv y := by
  classical
  by_contra hn
  unfold Same at h
  rw [check_beq,ite_eq_right hn] at h
  exact G.bot h

theorem Access.identify (c : Access G I) :
    ∃ e : Trace M I ≃ {z : World G // Belongs z (value G _ c.named)},
      ∀ i, (e i).val = value G _ (c.key _ i.property) := by
  let f (i : Trace M I) : {z : World G // Belongs z (value G _ c.named)} :=
    ⟨value G _ (c.key _ i.property),c.mem i.property⟩
  have hi : Function.Injective f := fun i j h => Subtype.ext
    (Raw.label_inj _ _ (check_inj (value_eq.mp (congrArg Subtype.val h))))
  have hs : Function.Surjective f := by
    rintro ⟨z,hz⟩
    induction z using Quotient.inductionOn with
    | _ w =>
      obtain ⟨i,hi',e⟩ := (c.range _ w.property).mp hz
      exact ⟨⟨i,hi'⟩,Subtype.ext (value_eq.mpr (Same.symm e))⟩
  exact ⟨Equiv.ofBijective f ⟨hi,hs⟩,fun _ => rfl⟩

abbrev lengthName (B : Type u) [CompleteBooleanAlgebra B] (τ : Ordinal.{u}) :=
  (check (ordPreset τ) : Name B)
abbrev indexName (B : Type u) [CompleteBooleanAlgebra B] (τ : Ordinal.{u})
    (j : τ.ToType) := (check (ordLabel τ j) : Name B)
def slotIndex (B : Type u) [CompleteBooleanAlgebra B] (τ : Ordinal.{u}) (k : slots τ) :=
  indexName B τ k.1

structure Length (G : Generic M B) (τ : Ordinal.{u}) : Prop where
  own : Own M (lengthName B τ)
  code : Own M (slotIndex B τ)
  segment : ∀ y : Name B, Own M y → In G y (lengthName B τ) →
    ∃ j : τ.ToType, Has M j ∧ Same G y (indexName B τ j)

theorem length (τ : Ordinal.{u}) : ∀ᶠ M in club, ∀ G : Generic M B, Length G τ := by
  have h (y : Name B) : Truth (mem y (lengthName B τ))
      (fun M G => ∃ j : τ.ToType, Has M j ∧ Same G y (indexName B τ j)) := by
    rw [lengthName,checkedRoster_mem]
    exact Truth.someS fun j => Truth.atom _
  filter_upwards [own (lengthName B τ),own (slotIndex B τ),diagonal h] with M ho hc hm G
  exact ⟨ho,hc,fun y hy => (hm y hy G).mp⟩

def address (s : Indexing G I κ τ) (o : Length G τ) (j : Trace M τ.ToType) : World G :=
  value G _ ((s.access.code _ o.code).2.1 (key j.val) (s.inKey _ j.property))

theorem index_graph (r : Frame G I κ) (s : Indexing G I κ τ) (o : Length G τ) :
    ∃ f, FunctionOn r.laws.pairs (Domains.indexSet s) (value G _ o.own) f ∧
      (∀ j, Edge r.laws.pairs f (Domains.slotAt s j) (address s o j)) ∧
      ∀ y, Belongs y (value G _ o.own) → ∃! x, Edge r.laws.pairs f x y := by
  have h := s.access.graph_mem r.laws o.own o.code (fun i _ =>
    G.mono (checkedRoster_mem_at τ i.1).ge G.top)
  have hf := (s.access.code _ o.code).1
  have hg := (r.laws.spaceOf s.access.named o.own (value G _ hf)).mp h
  refine ⟨_,hg,fun j => edge_graph.mpr (same_refl _),fun y => Quotient.inductionOn y ?_⟩
  rintro ⟨z,hz⟩ hy
  obtain ⟨j,hj,he⟩ := o.segment z hz hy
  refine ⟨Domains.slotAt s ⟨j,hj⟩,edge_graph.mpr he,fun x hx => ?_⟩
  obtain ⟨k,rfl⟩ := (Domains.slots_exact s _).mp (edge_parts hg hx).1
  have e : Same G z (indexName B τ k.val) :=
    (edge_graph (i := key k.val) (t := slotIndex B τ)).mp hx
  have eq : k = (⟨j,hj⟩ : Trace M τ.ToType) := Subtype.ext
    (ordLabel_inj _ _ _ (check_inj (Same.trans (Same.symm e) he)))
  exact congrArg (Domains.slotAt s) eq

theorem index_size (r : Frame G I κ) (s : Indexing G I κ τ) (o : Length G τ) :
    Equinumerous r.laws.pairs (Domains.indexSet s) (value G _ o.own) := by
  obtain ⟨_,hf,_,hu⟩ := index_graph r s o
  exact ⟨_,hf,hu⟩

variable [Nontrivial I] {X : I → Type u}
namespace Domains
variable (d : Domains G κ X) (s : Indexing G I κ τ)

def positions : World G := value G _ d.frame.index.named
def points : World G := value G _ d.site.named
def faces : World G := value G _ d.face.named
def axis (i : I) : World G := value G _ (d.axes i).named
def alphabet : World G := value G _ d.frame.k
def reals : World G := value G _ d.frame.c

theorem spaces :
    SpaceOf d.frame.laws.pairs d.positions d.alphabet d.args ∧
    SpaceOf d.frame.laws.pairs d.args d.reals d.rules ∧
    SpaceOf d.frame.laws.pairs d.points d.reals d.outputs ∧
    SpaceOf d.frame.laws.pairs d.faces d.alphabet d.assignments ∧
    SpaceOf d.frame.laws.pairs (indexSet s) d.rules (d.lists s) ∧
    PowerOf d.rules d.catalogue :=
  ⟨d.frame.laws.spaceOf _ _,d.frame.laws.spaceOf _ _,d.frame.laws.spaceOf _ _,
    d.frame.laws.spaceOf _ _,d.lists_spec s,d.catalogue_spec⟩

theorem axis_exact (i : I) :
    ∃ e : Axes X M i ≃ {z : World G // Belongs z (d.axis i)},
      ∀ j, (e j).val = value G _ ((d.axes i).key _ j.property) := (d.axes i).identify

theorem point_exact :
    ∃ e : Tuple (Axes X M) ≃ {z : World G // Belongs z d.points},
      ∀ x, (e x).val = d.siteAt ⟨forget X x,(d.closed.tuple _).mpr fun i => (x i).property⟩ := by
  obtain ⟨g,hg⟩ := d.site.identify
  let f (x : Tuple (Axes X M)) : Trace M (sites X) :=
    ⟨coord X (forget X x),d.point _ ((d.closed.tuple _).mpr fun i => (x i).property)⟩
  have hi : Function.Injective f := by
    intro x y e
    have eq : forget X x = forget X y := eq_of_heq (Sigma.mk.inj (congrArg Subtype.val e)).2
    exact funext fun i => Subtype.ext (congrFun eq i)
  have hs : Function.Surjective f := by
    rintro ⟨⟨⟨⟩,x⟩,hx⟩
    exact ⟨fun i => ⟨x i,(d.closed.tuple x).mp (d.fromPoint _ hx) i⟩,rfl⟩
  exact ⟨(Equiv.ofBijective f ⟨hi,hs⟩).trans g,fun x => hg _⟩

end Domains

end IU1794.Extension.Internal
end
