import GraphCardinals1794

/-! For an old finite domain the entire graph function space into an old set is itself old. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

variable {I : Type (u+1)} {v : I → Obj.{u}}

theorem Ground.functions (d : Ground V) (ha : a ∈ V) (hb : b ∈ V) :
    ∃ A ∈ V, FullFunctions V a b A := by
  obtain ⟨_,ht,pr⟩ := d.product ha hb
  obtain ⟨_,hp,m⟩ := d.power ht
  have fm : Formula V (SetFunction a b) := by unfold SetFunction; ground_formula
  obtain ⟨_,hs,r⟩ := d.sep hp _ fm
  refine ⟨_,hs,fun f hf => (r _).trans ⟨And.right,fun h => ⟨(m _ hf).mpr ?_,h⟩⟩⟩
  exact PSet.subset_iff.mpr fun z hz => (pr _).mpr (h.1 _ hz)

theorem fn_ext (u : SetFunction a b f) (t : SetFunction a b h)
    (eq : ∀ x ∈ a, ∀ y ∈ b, pairSet x y ∈ f → pairSet x y ∈ h) : f.Equiv h := by
  apply PSet.Mem.ext
  intro z
  constructor
  · intro hz
    obtain ⟨_,hx,_,hy,e⟩ := u.1 _ hz
    exact (PSet.Mem.congr_left e).mpr (eq _ hx _ hy ((PSet.Mem.congr_left e).mp hz))
  · intro hz
    obtain ⟨_,hx,_,hy,e⟩ := t.1 _ hz
    obtain ⟨_,hw,r⟩ := (u.2 _ hx).1
    have ey := (t.2 _ hx).2 _ hw _ hy (eq _ hx _ hw r) ((PSet.Mem.congr_left e).mp hz)
    exact (PSet.Mem.congr_left e).mpr ((PSet.Mem.congr_left (pairSet_congr (.refl _) ey)).mp r)

theorem Ground.graph_of_values [Finite I] (d : Ground V) (ha : a ∈ V) (hb : b ∈ V)
    (e : Enumeration a v) (w : I → Obj.{u}) (h : ∀ i, w i ∈ b) :
    ∃ f ∈ V, SetFunction a b f ∧ ∀ i, pairSet (v i) (w i) ∈ f := by
  obtain ⟨f,hf,r⟩ := d.finite_graph ha I (fun i => pairSet (v i) (w i))
    (fun i => d.ordered (d.trans ha (e.inside i)) (d.trans hb (h i)))
  refine ⟨_,hf,⟨?_,fun x hx => ⟨?_,?_⟩⟩,fun i => (r _).mpr ⟨i,.refl _⟩⟩
  · intro z hz
    obtain ⟨i,t⟩ := (r z).mp hz
    exact ⟨_,e.inside i,_,h i,t⟩
  · obtain ⟨i,m⟩ := (e.all _).mp hx
    exact ⟨_,h i,(r _).mpr ⟨i,pairSet_congr m (.refl _)⟩⟩
  · intro y _ z _ m n
    obtain ⟨i,l⟩ := (r _).mp m
    obtain ⟨j,t⟩ := (r _).mp n
    obtain ⟨ei,u⟩ := groundPair_inj l
    obtain ⟨ej,u'⟩ := groundPair_inj t
    have : i = j := e.inj _ _ (ei.symm.trans ej)
    subst j
    exact u.trans u'.symm

theorem Ground.finite_member [Finite I] (d : Ground V) (ha : a ∈ V) (hb : b ∈ V)
    (e : Enumeration a v) (fn : SetFunction a b f) : f ∈ V := by
  choose w hw r using fun i => (fn.2 _ (e.inside i)).1
  obtain ⟨g,hg,t,u⟩ := d.graph_of_values ha hb e w hw
  apply (PSet.Mem.congr_left (fn_ext t fn ?_)).mp hg
  intro x hx y hy m
  obtain ⟨i,ei⟩ := (e.all _).mp hx
  have ey := (t.2 _ (e.inside i)).2 _ (hw i) _ hy (u i)
    ((PSet.Mem.congr_left (pairSet_congr ei (.refl _))).mp m)
  exact (PSet.Mem.congr_left (pairSet_congr ei.symm ey)).mp (r i)

theorem Ground.finite_space [Finite I] {U : Obj.{u}} (d : Ground V) (ha : a ∈ V)
    (hb : b ∈ V) (e : Enumeration a v) (old : V ⊆ U) (tr : Trans U)
    (hs : S ∈ U) (p : FullFunctions U a b S) :
    S ∈ V ∧ ∀ x, x ∈ S ↔ SetFunction a b x := by
  obtain ⟨A,hA,f⟩ := d.functions ha hb
  have eq (x) : x ∈ S ↔ SetFunction a b x :=
    ⟨fun h => (p _ (tr hs h)).mp h,
      fun h => (p _ (PSet.subset_iff.mp old (d.finite_member ha hb e h))).mpr h⟩
  have u : S.Equiv A := PSet.Mem.ext fun x => (eq x).trans
    ⟨fun h => (f _ (d.finite_member ha hb e h)).mpr h,fun h => (f _ (d.trans hA h)).mp h⟩
  exact ⟨(PSet.Mem.congr_left u).mpr hA,eq⟩

end IU1794.Extension.Internal.Ordinary.Total
end
