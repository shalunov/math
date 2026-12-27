import FiniteSlices1795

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

/-- Three relations in V on common bounds, indexed by the very same omega. -/
structure DomainsOn (V O Θ K : S.{u}) where
  siteBox : Bounds V O Θ
  argBox : Bounds V O K
  tags : S.{u}
  tagsIn : tags ∈ V
  tagged : rectangle O siteBox.allGraphs tags
  sites : S.{u}
  faces : S.{u}
  args : S.{u}
  sitesIn : sites ∈ V
  facesIn : faces ∈ V
  argsIn : args ∈ V
  siteRows : Members O siteBox.allGraphs sites (fun n s => SetFunction n Θ s)
  faceRows : Members O tags faces (FaceAt V Θ)
  argRows : Members O argBox.allGraphs args (fun n a => SetFunction n K a)
  site : ∀ n f, pairSet n f ∈ sites ↔ n ∈ O ∧ f ∈ V ∧ SetFunction n Θ f
  face : ∀ n i f, pairSet n (pairSet i f) ∈ faces ↔ n ∈ O ∧ i ∈ n ∧ f ∈ V ∧
    ∃ d ∈ V, Deleted n i d ∧ SetFunction d Θ f
  arg : ∀ n f, pairSet n f ∈ args ↔ n ∈ O ∧ f ∈ V ∧ SetFunction n K f

theorem functionRows (c : Frame V m) (ho : O ∈ V) (hy : Y ∈ V)
    (down : ∀ n ∈ O, Normalize.sub n O) (b : Bounds V O Y) :
    ∃ s ∈ V, Members O b.allGraphs s (fun n f => SetFunction n Y f) ∧
      ∀ n f, pairSet n f ∈ s ↔ n ∈ O ∧ f ∈ V ∧ SetFunction n Y f := by
  have h : Relation c (fun n f => SetFunction n Y f) := fun a f => functionD a (con c hy) f
  obtain ⟨s,hs,u⟩ := h.collect ho b.graphsIn
  refine ⟨_,hs,u,fun n f => ?_⟩
  rw [memberPair u]
  exact ⟨fun ⟨a,t,v⟩ => ⟨a,c.down b.graphsIn t,v⟩,
    fun ⟨a,t,v⟩ => ⟨a,b.contains (down _ a) t v,v⟩⟩

theorem canonicalDomains (c : Frame V m) (ho : O ∈ V) (ht : Θ ∈ V) (hk : K ∈ V)
    (down : ∀ n ∈ O, Normalize.sub n O) : Nonempty (DomainsOn V O Θ K) := by
  obtain ⟨b⟩ := bounds c ho ht
  obtain ⟨a⟩ := bounds c ho hk
  obtain ⟨t,hu,prod⟩ := c.prod ho b.graphsIn
  obtain ⟨s,hs,sr,sp⟩ := functionRows c ho ht down b
  obtain ⟨r,hr,ar,ap⟩ := functionRows c ho hk down a
  have q : Relation c (FaceAt V Θ) := faceD c ht
  obtain ⟨w,hw,fr⟩ := q.collect ho hu
  refine ⟨b,a,t,hu,prod,s,w,r,hs,hw,hr,sr,fr,ar,sp,?_,ap⟩
  intro n i f
  rw [memberPair fr,facePair]
  refine ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,?_,h.2⟩⟩
  obtain ⟨hn,hi,hf,d,_,e,g⟩ := h
  exact (prodPair prod).mpr ⟨down n hn i hi,b.contains
    (fun _ u => down n hn _ (e.1 _ u).1) hf g⟩

/-- Literal slices, without a supplementary collection principle. -/
theorem sectionIn (c : Frame V m) {b s n : S.{u}} {r : S.{u} → S.{u} → Prop}
    (hb : b ∈ V) (hs : s ∈ V) (p : Members O b s r) (hn : n ∈ V) :
    ∃ a ∈ V, ∀ f, f ∈ a ↔ pairSet n f ∈ s := by
  obtain ⟨a,ha,q⟩ := separate c hb (fun f => pairSet n f ∈ s)
    ((con c hs).edge (con c hn) (var c))
  refine ⟨a,ha,fun f => ?_⟩
  rw [q]
  exact ⟨And.right,fun h => ⟨((memberPair p).mp h).2.1,h⟩⟩

end IU1795.Ordinary.Canonical
end
