import SmallEnumeration1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Weight
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary IU1795.Ordinary.Normalize
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K J L W Y : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
variable {F I T Z X U P Q E H a b i j t r f β τ : S.{u}} {N : Clock O}
variable {d : Raw.{u}}

def alongList (T E L i a : S.{u}) :=
  ∃ t ∈ T, pairSet i t ∈ E ∧ pairSet t a ∈ L

theorem compose (c : Frame V m) (hi : I ∈ V) (ht : T ∈ V) (hw : W ∈ V)
    (e : Enumerates V I T E) (hl : L ∈ V) (fn : SetFunction T W L) :
    ∃ D ∈ V, Graph I W D (alongList T E L) := by
  have d : Relation c (alongList T E L) := fun x y =>
    (con c ht).some (((con c e.1).edge x.wk (var c)).and ((con c hl).edge (var c) y.wk))
  apply d.graph hi hw
  intro i h
  constructor
  · obtain ⟨_,u,v⟩ := (e.2.1.2 i h).1
    obtain ⟨_,x,y⟩ := (fn.2 _ u).1
    exact ⟨_,x,_,u,v,y⟩
  rintro a _ b _ ⟨_,_,x,y⟩ ⟨_,_,z,w⟩
  exact unique fn ((PSet.Mem.congr_left (pairSet_congr (unique e.2.1 x z) (.refl a))).mp y) w

variable {D₀ : S.{u}}

theorem RosterGraphs.present (s : RosterGraphs V N K T Y Z r F W L)
    (a : Family V N K T) (e : Enumerates V I T E) (hd : D₀ ∈ V)
    (p : Graph I W D₀ (alongList T E L)) : Presentations V N K I D₀ Y := by
  refine ⟨hd,s.cover.inside,?_,fun _ _ _ _ => unique p.1,?_⟩
  · intro z hz
    obtain ⟨_,hi,t,_,q⟩ := p.1.1 _ hz
    exact ⟨_,hi,t,q⟩
  intro i hi
  obtain ⟨t,ht,z⟩ := (e.2.1.2 _ hi).1
  obtain ⟨d,q,g,u,_⟩ := a.members _ ht
  obtain ⟨_,_,_,_,β,_,_,_,_,edge,l,b,x⟩ := s.read t ht d q g u
  exact ⟨d.indexed K β,⟨(p.2 _ hi _ (typed s.attached.1 edge).2).mpr ⟨_,ht,z,edge⟩,l,x⟩,b⟩

/-- Both directions are retained. The presentation graph is total and
each original tuple has a list position with its own padded basis. -/
structure Prepared (V : S.{u}) (N : Clock O) (K T I E D₀ Y : S.{u}) : Prop where
  enumeration : Enumerates V I T E
  graphs : ∃ Z r F W L, RosterGraphs V N K T Y Z r F W L ∧ Graph I W D₀ (alongList T E L)
  presentations : Presentations V N K I D₀ Y
  includes : ∀ t ∈ T, ∀ d : Raw, t.Equiv d.code → d.Sound V → d.Alternative V N →
    ∃ i ∈ I, pairSet i t ∈ E ∧ ∃ U ∈ V, ∃ f ∈ V, ∃ β ∈ V, Witness d.opens K U f ∧
      Graph K d.opens β (pad d.X U f) ∧ Normalize.Entry V K D₀ Y i (d.indexed K β) ∧
        Allowed V N (d.indexed K β)

theorem prepareRoster {ι π : Type u} [LinearOrder ι] [LinearOrder π] [WellFoundedLT π]
    (c : Frame V m) (u : UnionClosure V) (ac : InternalChoice V)
    (o : PresentedOrdinal K ι) (q : PresentedOrdinal P π) (hk : K ∈ V) (hp : P ∈ V)
    (a : Family V N K T) (h : shorter V T P) :
    ∃ I ∈ P, ∃ E D₀ Y, Prepared V N K T I E D₀ Y := by
  obtain ⟨Y,Z,r,F,W,L,s⟩ := simultaneous c u ac o hk a
  obtain ⟨I,hi,E,e⟩ := enumerate c q hp a.codes h
  obtain ⟨D₀,hd,p⟩ := compose c (c.down hp hi) a.codes s.target e s.roster s.attached.1
  refine ⟨I,hi,E,D₀,Y,e,⟨Z,r,F,W,L,s,p⟩,s.present a e hd p,?_⟩
  intro t ht d eq g alt
  obtain ⟨i,hj,edge⟩ := e.2.2 t ht
  obtain ⟨_,hu,_,hf,_,hb,w,b,_,l,mul,v,sub⟩ := s.read t ht d eq g alt
  exact ⟨i,hj,edge,_,hu,_,hf,_,hb,w,b,⟨(p.2 _ hj _ (typed s.attached.1 l).2).mpr
    ⟨_,ht,edge,l⟩,mul,sub⟩,v⟩

end IU1795.Ordinary.Weight
end
