import MetricRefinement1795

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
variable {h a b i j s t v w U P Q : S.{u}} {d : Row.{u}} {H : Hosts V}

def rectangle (a b p : S.{u}) :=
  ∀ t, t ∈ p ↔ ∃ x ∈ a, ∃ y ∈ b, t.Equiv (pairSet x y)

theorem graphBound {X Z P f : S.{u}} (fn : SetFunction X Z f)
    (hx : sub X Y) (hz : sub Z W) (q : rectangle Y W P) : f ⊆ P := by
  apply PSet.subset_iff.mpr
  intro t u
  obtain ⟨_,x,_,y,e⟩ := fn.1 _ u
  exact (q _).mpr ⟨_,hx _ x,_,hz _ y,e⟩

/-- No separate collection of possible presentations is needed.
Form an ambient product from Y and K and bound each of the seven entries. -/
theorem codeBound (c : Frame V m) (hy : Y ∈ V) (hk : K ∈ V) :
    ∃ W ∈ V, ∀ d : Row, d.Laws V K → sub d.X Y → d.code ∈ W := by
  obtain ⟨p,hp,pow⟩ := c.power hy
  obtain ⟨t,ht,top⟩ := c.power hp
  obtain ⟨i,hi,idx⟩ := c.power hk
  obtain ⟨l,hl,idxOpen⟩ := c.prod hk hp
  obtain ⟨b,hb,bases⟩ := c.power hl
  obtain ⟨q,hq,yy⟩ := c.prod hy hy
  obtain ⟨v,hv,invs⟩ := c.power hq
  obtain ⟨w,hw,yyy⟩ := c.prod hq hy
  obtain ⟨u,hu,muls⟩ := c.power hw
  obtain ⟨_,h₁,s₁⟩ := c.prod hp hy
  obtain ⟨_,h₂,s₂⟩ := c.prod hu hv
  obtain ⟨_,h₃,s₃⟩ := c.prod hi hb
  obtain ⟨_,h₄,s₄⟩ := c.prod ht h₃
  obtain ⟨_,h₅,s₅⟩ := c.prod h₂ h₄
  obtain ⟨_,h₆,s₆⟩ := c.prod h₁ h₅
  refine ⟨_,h₆,fun d g s => ?_⟩
  have op : sub d.opens p := fun _ o =>
    (pow _ (c.down g.topology o)).mpr (PSet.subset_iff.mpr
      (fun _ h => s _ (g.subsets _ o _ h)))
  obtain ⟨D,_,sq,fn⟩ := g.binary
  have dd : sub D q := by
    intro x hx
    obtain ⟨_,a,_,z,e⟩ := (sq _).mp hx
    exact (yy _).mpr ⟨_,s _ a,_,s _ z,e⟩
  exact (prodPair s₆).mpr ⟨(prodPair s₁).mpr
    ⟨(pow _ g.carrier).mpr (PSet.subset_iff.mpr s),s _ g.unit⟩,
    (prodPair s₅).mpr ⟨(prodPair s₂).mpr
      ⟨(muls _ g.product).mpr (graphBound fn dd s yyy),
       (invs _ g.inverse).mpr (graphBound g.unary s s yy)⟩,
    (prodPair s₄).mpr ⟨(top _ g.topology).mpr (PSet.subset_iff.mpr op),
    (prodPair s₃).mpr ⟨(idx _ g.indices).mpr (PSet.subset_iff.mpr g.bounded),
      (bases _ g.basis).mpr (graphBound g.indexed g.bounded op idxOpen)⟩⟩⟩⟩

def Allowed (V : S.{u}) (N : Clock O) (d : Row.{u}) :=
  (∃ δ Z, Compatible V N d δ Z) ∨ d.SIN V

/-- One internal graph L on J. A metric or invariant neighborhood
witness is needed only per host, with no joint choice of the witnesses. -/
structure Presentations (V : S.{u}) (N : Clock O) (K J L Y : S.{u}) : Prop where
  graph : L ∈ V
  bound : Y ∈ V
  typed : ∀ z ∈ L, ∃ h ∈ J, ∃ t, z.Equiv (pairSet h t)
  functional : ∀ h ∈ J, ∀ x y, pairSet h x ∈ L → pairSet h y ∈ L → x.Equiv y
  rows : ∀ h ∈ J, ∃ d : Row, Entry V K L Y h d ∧ Allowed V N d

theorem Presentations.listed {N : Clock O} (r : Presentations V N K J L Y)
    (c : Frame V m) (hj : J ∈ V) (hk : K ∈ V) :
    ∃ W, Listed V K J L W Y ∧ ∀ t, t ∈ W ↔ ∃ h ∈ J, pairSet h t ∈ L := by
  obtain ⟨B₀,hB,q⟩ := codeBound c r.bound hk
  obtain ⟨W,hW,u⟩ := separate c hB (fun t => ∃ h ∈ J, pairSet h t ∈ L)
    ((con c hj).some ((con c r.graph).edge (var c) (var c).wk))
  have range (t) : t ∈ W ↔ ∃ h ∈ J, pairSet h t ∈ L := by
    rw [u]
    refine ⟨And.right,fun p => ⟨?_,p⟩⟩
    obtain ⟨_,hh,e⟩ := p
    obtain ⟨d,g,_⟩ := r.rows _ hh
    exact (PSet.Mem.congr_left (r.functional _ hh _ _ e g.edge)).mpr (q d g.laws g.bounded)
  refine ⟨_,⟨hj,hW,r.graph,r.bound,⟨?_,?_⟩,?_⟩,range⟩
  · intro z hz
    obtain ⟨_,hh,t,e⟩ := r.typed _ hz
    exact ⟨_,hh,t,(range _).mpr ⟨_,hh,(PSet.Mem.congr_left e).mp hz⟩,e⟩
  · intro h hh
    obtain ⟨d,g,_⟩ := r.rows _ hh
    exact ⟨⟨_,(range _).mpr ⟨_,hh,g.edge⟩,g.edge⟩,fun _ _ _ _ => r.functional _ hh _ _⟩
  intro h hh
  obtain ⟨d,g,_⟩ := r.rows _ hh
  exact ⟨d,g.edge,g.laws,g.bounded⟩

end IU1795.Ordinary.Normalize
end
