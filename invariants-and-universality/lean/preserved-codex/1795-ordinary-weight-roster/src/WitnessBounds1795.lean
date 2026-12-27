import WitnessFormula1795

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

variable {B₀ : S.{u}}

def Local (V K : S.{u}) (d : Raw.{u}) (b : S.{u}) :=
  ∃ U ∈ V, ∃ f ∈ V, ∃ β ∈ V, b.Equiv (pack U f β) ∧ Valid d.X d.opens K U f β

theorem local_iff (c : Frame V m) (hk : K ∈ V) (g : d.Sound V) (e : t.Equiv d.code) :
    Candidate V K t b ↔ Local V K d b := by
  have p := g.projected c e
  constructor
  · rintro ⟨U,hu,f,hf,β,hb,q,_,_,_,_,x,y,r⟩
    have v : Relation c (fun X τ => Valid X τ K U f β) := fun a b =>
      validD a b (con c hk) (con c hu) (con c hf) (con c hb)
    exact ⟨_,hu,_,hf,_,hb,q,(v.congr g.carrier g.topology
      ((p.1 _).mp x) ((p.2.1 _).mp y)).mpr r⟩
  rintro ⟨_,hu,_,hf,_,hb,q,r⟩
  exact ⟨_,hu,_,hf,_,hb,q,_,g.carrier,_,g.topology,
    (p.1 _).mpr (.refl _),(p.2.1 _).mpr (.refl _),r⟩

/-- A single ambient set for all choices of open families, injections
and padded basis graphs across all rows. -/
theorem ambient (c : Frame V m) (hk : K ∈ V) (hy : Y ∈ V) :
    ∃ Z ∈ V, ∀ d : Raw, d.Sound V → Normalize.sub d.X Y →
      ∀ b, Local V K d b → b ∈ Z := by
  obtain ⟨p,hp,px⟩ := c.power hy
  obtain ⟨q,hq,pp⟩ := c.power hp
  obtain ⟨_,hl,left⟩ := c.prod hp hk
  obtain ⟨_,hr,right⟩ := c.prod hk hp
  obtain ⟨_,hi,inj⟩ := c.power hl
  obtain ⟨_,hb,bas⟩ := c.power hr
  obtain ⟨_,hv,pair⟩ := c.prod hq hi
  obtain ⟨_,hz,triple⟩ := c.prod hv hb
  refine ⟨_,hz,?_⟩
  rintro d g s b ⟨U,hu,_,hf,_,hβ,e,w,pad'⟩
  have op : Normalize.sub d.opens p := fun _ o =>
    (px _ (c.down g.topology o)).mpr (PSet.subset_iff.mpr
      (fun _ h => s _ (g.subsets _ o _ h)))
  have small : Normalize.sub U p := fun _ a => op _ (w.1.1 _ a)
  exact (PSet.Mem.congr_left e).mpr ((prodPair triple).mpr ⟨(prodPair pair).mpr
    ⟨(pp _ hu).mpr (PSet.subset_iff.mpr small),
     (inj _ hf).mpr (graphBound w.2.1 small (fun _ u => u) left)⟩,
    (bas _ hβ).mpr (graphBound pad'.1 (fun _ u => u) op right)⟩)

structure Fibers (V K T Z r : S.{u}) : Prop where
  bound : Z ∈ V
  inside : r ∈ V
  graph : Members T Z r (Candidate V K)
  exactAt : ∀ t ∈ T, ∀ d : Raw, t.Equiv d.code → d.Sound V →
    ∀ b, pairSet t b ∈ r ↔ Local V K d b
  total : ∀ t ∈ T, ∃ b ∈ Z, pairSet t b ∈ r

theorem makeFibers (c : Frame V m) (hk : K ∈ V) (a : Family V N K T)
    (y : Cover V T Y) : ∃ Z r, Fibers V K T Z r := by
  obtain ⟨Z,hz,q⟩ := ambient c hk y.inside
  obtain ⟨r,hr,h⟩ := Relation.collect (candidateD c hk) a.codes hz
  have read (t) (ht : t ∈ T) (d : Raw) (e : t.Equiv d.code) (g : d.Sound V) (b) :
      pairSet t b ∈ r ↔ Local V K d b := by
    rw [memberPair h,local_iff c hk g e]
    exact ⟨fun p => p.2.2,fun p => ⟨ht,q d g (y.bounds c ht e g) _ p,p⟩⟩
  refine ⟨Z,r,hz,hr,h,read,fun t ht => ?_⟩
  obtain ⟨d,e,g,_,_,hu,_,hf,w⟩ := a.members _ ht
  obtain ⟨_,hb,p⟩ := makePad c g hk hu hf w
  have l : Local V K d (pack _ _ _) := ⟨_,hu,_,hf,_,hb,.refl _,w,p⟩
  exact ⟨_,q _ g (y.bounds c ht e g) _ l,(read t ht d e g _).mpr l⟩

end IU1795.Ordinary.Weight
end
