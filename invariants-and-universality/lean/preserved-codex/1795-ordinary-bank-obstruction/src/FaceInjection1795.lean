import FaceSquare1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

variable {I : Type u} [Nontrivial I] {X : I → Type u} {v : View M X κ}
variable {n S₀ F₀ f g a b i j : S.{u}} {k : ℕ} {p : Fin k ≃ I}

variable {cols : Columns V M X Θ}

def Moves (X : I → Type u) (M : Hull.{u}) (V n Θ S₀ f : S.{u}) (N : Clock O)
    (p : Fin k ≃ I) (z t : S.{u}) :=
  ∃ (x : Tuple (Axes X M)) (i : I), z.Equiv (slot X M x i) ∧ Across X M V n Θ S₀ f N p x i t

theorem movesD [Fintype I] (c : Frame V m) (ho : O ∈ V) (ht : Θ ∈ V) (hn : n ∈ V)
    (d : DomainsIn V θ v) (s : Slots V M X) (hs : S₀ ∈ V)
    (hf : f ∈ V) (N : Clock O) (p : Fin k ≃ I) :
    Relation c (Moves X M V n Θ S₀ f N p) := by
  choose r hr fr edge using s.erase
  let q (i : I) (z t : S.{u}) := ∃ u ∈ axisSet M (sites X), pairSet u z ∈ r i ∧
    ∃ a ∈ S₀, pairSet u a ∈ f ∧ Deletion V n Θ a (pos N p i) t
  have rel (i : I) : Relation c (q i) := fun z t =>
    (con c d.sites).some (((con c (hr i)).edge (var c) z.wk).and
      ((con c hs).some (((con c hf).edge (var c).wk (var c)).and
        (deletionD (con c hn) (con c ht) (var c) (con c (c.down ho (N.mem _))) t.wk.wk))))
  intro A R x y z t
  refine (anyFinite (p := fun i w => q i (x w) (y w)) (fun i => rel i z t)).iff ?_
  intro w
  constructor
  · rintro ⟨i,u,hu,v,a,ha,e,b⟩
    obtain ⟨l,g⟩ := (d.exact.points _).mp hu
    exact ⟨l,i,unique (fr i) ((shift g).mp v) (edge i _ (s.point l)),
      a,ha,(shift g).mp e,b⟩
  rintro ⟨l,i,h,a,ha,e,b⟩
  exact ⟨i,_,pointMem d l,(PSet.Mem.congr_left (pairSet_congr (.refl _) h)).mpr
    (edge i _ (s.point l)),a,ha,e,b⟩

structure Square (V : S.{u}) (M : Hull.{u}) (X : I → Type u) (n Θ S₀ F₀ : S.{u})
    (N : Clock O) (p : Fin k ≃ I) (f g : S.{u}) : Prop where
  siteIn : f ∈ V
  site : Injection (axisSet M (sites X)) S₀ f
  faceIn : g ∈ V
  face : Injection (axisSet M (TaggedFace X)) F₀ g
  square : ∀ x : Tuple (Axes X M), ∀ a, pairSet (siteKey X M x) a ∈ f →
    ∀ i t, t ∈ F₀ → (pairSet (slot X M x i) t ∈ g ↔ Deletion V n Θ a (pos N p i) t)

theorem makeSquare [Fintype I] (c : Frame V m) (ho : O ∈ V) (ht : Θ ∈ V)
    (down : ∀ n ∈ O, Normalize.sub n O) (e : n.Equiv (N.tick k)) (d : DomainsIn V θ v)
    (s : Slots V M X) (sl : Slice V n Θ S₀ F₀) (m₀ : SiteMap cols N p S₀ f) :
    ∃ g, Square V M X n Θ S₀ F₀ N p f g := by
  have hn := c.down ho ((PSet.Mem.congr_left e).mpr (N.mem _))

  have maps : MapsTo (axisSet M (TaggedFace X)) F₀ (Moves X M V n Θ S₀ f N p) := by
    intro z hz
    constructor
    · obtain ⟨x,i,q⟩ := extendFace s d hz
      obtain ⟨a,ha,w⟩ := (m₀.inj.1.2 _ (pointMem d x)).1
      have u := c.down sl.sites ha
      obtain ⟨t,r,l⟩ := deletion c hn ht u ((sl.site _ u).mp ha) (posIn p e i)
      exact ⟨t,(sl.face _).mpr r,x,i,q,a,ha,w,l⟩
    rintro t h u j ⟨x,i,hx,r⟩ ⟨y,l,hy,w⟩
    exact (squareEq c down e d s sl m₀ h j r w).mpr (hx.symm.trans hy)
  obtain ⟨g,hg,fn,r⟩ := Relation.graph (movesD c ho ht hn d s sl.sites m₀.inside N p)
    d.faces sl.faces maps
  refine ⟨g,m₀.inside,m₀.inj,hg,⟨fn,?_⟩,?_⟩
  · intro t ht z hz w hw u b
    obtain ⟨x,i,hx,a⟩ := (r _ hz _ ht).mp u
    obtain ⟨y,j,hy,l⟩ := (r _ hw _ ht).mp b
    exact hx.trans (((squareEq c down e d s sl m₀ ht ht a l).mp (.refl _)).trans hy.symm)
  intro x a h i t u
  have ha := (typed m₀.inj.1 h).2
  have y := c.down sl.sites ha
  rw [r _ (d.faceMem x i) _ u]
  refine ⟨fun b => ?_,fun b => ⟨x,i,.refl _,a,ha,h,b⟩⟩
  obtain ⟨l,j,hx,w⟩ := b
  obtain ⟨z,hz,v⟩ := deletion c hn ht y ((sl.site _ y).mp ha) (posIn p e i)
  have eq := (squareEq (x₀ := x) (i := i) c down e d s sl m₀
    ((sl.face _).mpr hz) u ⟨a,ha,h,v⟩ w).mpr hx
  obtain ⟨b,hb,q,k⟩ := v
  exact ⟨b,hb,eq.symm.trans q,k⟩

end IU1795.Ordinary.Transport
end
