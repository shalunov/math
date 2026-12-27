import AttachBasis1795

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

/-- F chooses internal witnesses on the entire original set T.
L is the internal map to the corresponding seven-entry tuples. -/
structure RosterGraphs (V : S.{u}) (N : Clock O) (K T Y Z r F W L : S.{u}) : Prop where
  cover : Cover V T Y
  fibers : Fibers V K T Z r
  chosen : F ∈ V
  choice : SetFunction T Z F
  subset : F ⊆ r
  target : W ∈ V
  roster : L ∈ V
  attached : Graph T W L (upgrade V K Z F)
  read : ∀ t ∈ T, ∀ d : Raw, t.Equiv d.code → d.Sound V → d.Alternative V N →
    ∃ U ∈ V, ∃ f ∈ V, ∃ β ∈ V, Witness d.opens K U f ∧ Graph K d.opens β (pad d.X U f) ∧
      pairSet t (pack U f β) ∈ F ∧ pairSet t (d.indexed K β).code ∈ L ∧
      (d.indexed K β).Laws V K ∧ Allowed V N (d.indexed K β) ∧ Normalize.sub d.X Y

variable {ι : Type u} [LinearOrder ι]

theorem simultaneous (c : Frame V m) (u : UnionClosure V) (ac : InternalChoice V)
    (o : PresentedOrdinal K ι) (hk : K ∈ V) (a : Family V N K T) :
    ∃ Y Z r F W L, RosterGraphs V N K T Y Z r F W L := by
  obtain ⟨Y,y⟩ := carrierCover c u a
  obtain ⟨Z,r,g⟩ := makeFibers c hk a y
  obtain ⟨F,hF,fn,s⟩ := ac a.codes g.bound g.inside g.graph.1 g.total
  obtain ⟨W,hw,bound⟩ := codeBound c y.inside hk
  have total : MapsTo T W (upgrade V K Z F) := by
    intro t ht
    obtain ⟨d,e,hd,_⟩ := a.members _ ht
    obtain ⟨b,_,edge⟩ := (fn.2 _ ht).1
    obtain ⟨U,hu,f,hf,β,hb,p,w,graph⟩ :=
      (g.exactAt _ ht _ e hd b).mp (PSet.subset_iff.mp s edge)
    have l := rowLaws o hk hd w hb graph
    have q (j) : upgrade V K Z F t j ↔ j.Equiv (d.indexed K β).code :=
      upgradeRead c hd e fn edge hu hf hb p
    exact ⟨⟨_,bound _ l (y.bounds c ht e hd),(q _).mpr (.refl _)⟩,
      fun _ _ _ _ x z => ((q _).mp x).trans ((q _).mp z).symm⟩
  obtain ⟨L,hL,joined⟩ := Relation.graph (upgradeD c hk g.bound hF) a.codes hw total
  refine ⟨Y,Z,r,F,W,L,y,g,hF,fn,s,hw,hL,joined,?_⟩
  intro t ht d e hd alt
  obtain ⟨b,_,edge⟩ := (fn.2 _ ht).1
  obtain ⟨U,hu,f,hf,β,hb,p,w,graph⟩ :=
    (g.exactAt _ ht _ e hd b).mp (PSet.subset_iff.mp s edge)
  have l := rowLaws o hk hd w hb graph
  have small := y.bounds c ht e hd
  exact ⟨U,hu,f,hf,β,hb,w,graph,
    (PSet.Mem.congr_left (pairSet_congr (.refl _) p)).mp edge,
    (joined.2 _ ht _ (bound _ l small)).mpr
      ((upgradeRead c hd e fn edge hu hf hb p).mpr (.refl _)),l,d.allowed alt _ _,small⟩

end IU1795.Ordinary.Weight
end
