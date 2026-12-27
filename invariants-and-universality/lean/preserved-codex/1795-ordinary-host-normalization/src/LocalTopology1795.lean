import RosterReadback1795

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
variable {h a b i j r s t v w U P Q : S.{u}} {d : Row.{u}} {H : Hosts V}

theorem identityIndices (c : Frame V m) (hk : K ∈ V) (g : d.Laws V K) :
    ∃ I ∈ V, (∀ i, i ∈ I ↔ d.atIndex i d.e) ∧
      ∀ U ∈ d.opens, d.e ∈ U → ∃ i ∈ I, ∀ x, d.atIndex i x → x ∈ U := by
  obtain ⟨I,hI,f⟩ := separate c hk (fun i => d.atIndex i d.e)
    ((con c g.topology).some (((con c g.basis).edge (var c).wk (var c)).and
      ((con c (c.down g.carrier g.unit)).mem (var c))))
  have eq (i) : i ∈ I ↔ d.atIndex i d.e :=
    (f _).trans ⟨And.right,fun a => ⟨(g.basicPoint a).1,a⟩⟩
  refine ⟨_,hI,eq,fun U o e => ?_⟩
  obtain ⟨i,_,_,p,k,t,s⟩ := g.globalBase _ o _ e
  exact ⟨i,(eq i).mpr ⟨_,p,k,t⟩,fun _ w => s _ ((g.inOpen k).mp w)⟩

/-- A single graph of the selected indices, with the original host labels. -/
theorem identityFamily (c : Frame V m) (hj : J ∈ V) (hk : K ∈ V) (H : Hosts V) :
    ∃ f ∈ V, Members J K f (fun a i => ∃ e ∈ H.pool, H.one a e ∧ H.basic a i e) := by
  refine Relation.collect (c := c) ?_ hj hk
  exact fun a i => (con c H.poolIn).some
    ((H.oneD a.wk (var c)).and (H.basicD a.wk i.wk (var c)))

theorem Row.Laws.smallSquare (g : d.Laws V K) (o : U ∈ d.opens) (e : d.e ∈ U) :
    ∃ W ∈ d.opens, d.e ∈ W ∧ ∀ x ∈ W, ∀ y ∈ W, ∀ z, d.times x y z → z ∈ U := by
  obtain ⟨_,p,_,q,x,y,f⟩ := g.continuous (g.left _ g.unit) o e
  obtain ⟨_,u,both⟩ := g.inter p q
  exact ⟨_,u,(both _).mpr ⟨x,y⟩,fun _ l _ r => f _ ((both _).mp l).1 _ ((both _).mp r).2⟩

namespace Reads
variable (p : Reads H h d) (g : d.Laws V K)
include p g

theorem translated : H.allPts h (H.refines K h) := by
  rintro x _ px j _ ⟨u,_,_,hu,bu⟩
  have hx := (p.pt _).mp px
  obtain ⟨_,o,b,e⟩ := (p.basic _ _).mp bu
  have he := (PSet.Mem.congr_left ((p.one _).mp hu)).mp e
  obtain ⟨a,ha,inv⟩ := (g.unary.2 _ hx).1
  obtain ⟨_,_,Q,q,t,xx,f⟩ := g.continuous (g.invLaw inv).2 o he
  obtain ⟨i,hi,_,w,k,l,s⟩ := g.globalBase Q q _ xx
  refine ⟨i,g.bounded _ hi,(p.basic _ _).mpr ⟨_,w,k,l⟩,fun y _ py by' => ?_⟩
  have hy := (p.pt _).mp py
  obtain ⟨z,_,m⟩ := g.total ha hy
  have yz := s y ((g.inOpen k).mp ((p.basic _ _).mp by'))
  exact (p.near g).mpr ⟨z,⟨_,o,b,f _ t _ yz _ m⟩,
    (g.assoc (g.invLaw inv).1 m).mp (g.left _ hy)⟩

theorem square (j : S.{u}) (_ : j ∈ K) (u : H.basic h j d.e) :
    ∃ i ∈ K, H.basic h i d.e ∧ H.allPts h fun y => H.allPts h fun x =>
      H.basic h i y → H.near h i y x → H.basic h j x := by
  obtain ⟨_,o,b,e⟩ := (p.basic _ _).mp u
  obtain ⟨_,q,t,f⟩ := g.smallSquare o e
  obtain ⟨i,hi,_,w,k,l,s⟩ := g.globalBase _ q _ t
  refine ⟨i,g.bounded _ hi,(p.basic _ _).mpr ⟨_,w,k,l⟩,fun y _ _ x _ _ hy n => ?_⟩
  obtain ⟨z,hz,m⟩ := (p.near g).mp n
  exact (p.basic _ _).mpr ⟨_,o,b,f _ (s _ ((g.inOpen k).mp ((p.basic _ _).mp hy)))
    _ (s _ ((g.inOpen k).mp hz)) _ m⟩

theorem basis (C : Coding V O K Rl) (alt : H.separating C h d.e ∨ H.uniform K h d.e) :
    H.Basis C h d.e := by
  refine ⟨p.pool _ g.unit,(p.pt _).mpr g.unit,(p.one _).mpr (.refl _),
    fun _ _ v => (p.mul _ _ _).mpr (g.right _ ((p.pt _).mp v)),?_,?_,
    p.translated g,p.square g,alt⟩
  · intro u _ hu z _ pz k
    have eq := (p.one _).mp hu
    have q : d.times u z z :=
      (PSet.Mem.congr_left (pairSet_congr (pairSet_congr eq (.refl _)) (.refl _))).mpr
        (g.left _ ((p.pt _).mp pz))
    exact g.det q ((p.mul _ _ _).mp k)
  intro x _ _ y _ _ z _ _ w _ _ u v
  exact g.det ((p.mul _ _ _).mp u) ((p.mul _ _ _).mp v)

end Reads

end IU1795.Ordinary.Normalize
end
