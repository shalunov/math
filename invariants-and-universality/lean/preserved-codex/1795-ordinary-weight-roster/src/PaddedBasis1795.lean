import CarrierUnion1795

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

/-- On an unoccupied index, use the whole open group. -/
def pad (X U f i P : S.{u}) :=
  (P ∈ U ∧ pairSet P i ∈ f) ∨
  (P.Equiv X ∧ ¬∃ Q ∈ U, pairSet Q i ∈ f)

theorem padD {u v : A → S.{u}} (a : Ordinary.T c R x) (b : Ordinary.T c R y)
    (p : Ordinary.T c R z) (j : Ordinary.T c R u) (q : Ordinary.T c R v) :
    D c R (fun w => pad (x w) (y w) (z w) (u w) (v w)) :=
  ((q.mem b).and (p.edge q j)).or ((q.eq a).and (b.some (p.wk.edge (var c) j.wk)).neg)

theorem padMaps (h : Witness τ K U f) (o : X ∈ τ) : MapsTo K τ (pad X U f) := by
  intro i hi
  constructor
  · by_cases a : ∃ P ∈ U, pairSet P i ∈ f
    · obtain ⟨P,hp,e⟩ := a
      exact ⟨P,h.1.1 _ hp,Or.inl ⟨hp,e⟩⟩
    exact ⟨X,o,Or.inr ⟨.refl _,a⟩⟩
  rintro P _ Q _ (⟨u,v⟩ | ⟨u,v⟩) (⟨w,t⟩ | ⟨w,t⟩)
  · exact h.2.2 i hi P u Q w v t
  · exact (t ⟨_,u,v⟩).elim
  · exact (v ⟨_,w,t⟩).elim
  exact u.trans w.symm

theorem makePad (c : Frame V m) (g : d.Sound V) (hk : K ∈ V) (hu : U ∈ V) (hf : f ∈ V)
    (h : Witness d.opens K U f) :
    ∃ β ∈ V, Graph K d.opens β (pad d.X U f) := by
  have q : Relation c (pad d.X U f) := fun i p =>
    padD (con c g.carrier) (con c hu) (con c hf) i p
  exact q.graph hk g.topology (padMaps h g.top)

theorem ordinalDown {ι : Type u} [LinearOrder ι] (o : PresentedOrdinal K ι) :
    ∀ i ∈ K, Normalize.sub i K := by
  obtain ⟨v,mem,lt,_⟩ := o
  intro i hi j hj
  obtain ⟨a,e⟩ := (mem i).mp hi
  obtain ⟨b,_,f⟩ := (lt _ a).mp ((PSet.Mem.congr_right e).mp hj)
  exact (mem _).mpr ⟨b,f⟩

theorem rowLaws {ι : Type u} [LinearOrder ι] (o : PresentedOrdinal K ι)
    (hk : K ∈ V) (g : d.Sound V) (h : Witness d.opens K U f) (hb : β ∈ V)
    (p : Graph K d.opens β (pad d.X U f)) : (d.indexed K β).Laws V K := by
  refine ⟨g.carrier,g.unit,g.product,g.inverse,g.topology,hk,hb,g.binary,g.unary,
    g.left,g.right,g.invLaw,g.assoc,fun _ u => u,ordinalDown o,p.1,g.subsets,g.top,
    g.empty,g.inter,g.unions,g.hausdorff,g.continuous,g.inversion,?_⟩
  intro W hw a ha
  obtain ⟨P,hp,x,s⟩ := h.1.2 _ hw _ ha
  obtain ⟨i,hi,edge⟩ := (h.2.1.2 _ hp).1
  have op := h.1.1 _ hp
  exact ⟨i,hi,P,op,(p.2 _ hi _ op).mpr (.inl ⟨hp,edge⟩),x,s⟩

theorem singleHost {ι : Type u} [LinearOrder ι] (o : PresentedOrdinal K ι)
    (c : Frame V m) (hk : K ∈ V) (g : d.Sound V) (a : d.Alternative V N)
    (h : SmallWeight V d.opens K) :
    ∃ U ∈ V, ∃ f ∈ V, Witness d.opens K U f ∧ ∃ β ∈ V,
      Graph K d.opens β (pad d.X U f) ∧ (d.indexed K β).Laws V K ∧
        Allowed V N (d.indexed K β) := by
  obtain ⟨_,hu,_,hf,q⟩ := h
  obtain ⟨_,hb,p⟩ := makePad c g hk hu hf q
  exact ⟨_,hu,_,hf,q,_,hb,p,rowLaws o hk g q hb p,d.allowed a _ _⟩

end IU1795.Ordinary.Weight
end
