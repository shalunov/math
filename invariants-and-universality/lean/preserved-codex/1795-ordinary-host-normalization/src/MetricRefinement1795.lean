import DyadicDistance1795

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

variable {N : Clock O} {δ Z D₀ f : S.{u}} {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]

/-- A metric stream includes the very radius graph and the graph of
the least old indices. These are internal sets, even for non-ground rows. -/
structure MetricStream (V : S.{u}) (N : Clock O) (K : S.{u}) (d : Row.{u})
    (δ Z D₀ f s : S.{u}) : Prop where
  bounds : D₀ ∈ V
  pairs : squareSet O D₀
  internal : f ∈ V
  steps : Graph O D₀ f (radii N)
  selected : Graph O K s (leastAt K (fits d δ Z D₀ f))

theorem selectStream (c : Frame V m) (C : Coding V O K Rl) (ord : PresentedOrdinal K ι)
    (g : d.Laws V K) (u : Compatible V N d δ Z) :
    ∃ s ∈ C.streams, ∃ D₀ f, MetricStream V N K d δ Z D₀ f s := by
  obtain ⟨D₀,hD,q,f,hf,r⟩ := makeRadii c C.omega N
  obtain ⟨s,hs,l⟩ := leastGraph c C.kappa ord C.omega (fitsD c g u hD hf) (fitsTotal g u r)
  exact ⟨s,(C.funs _ hs).mpr l.1,D₀,f,hD,q,hf,r,l⟩

namespace MetricStream
variable (r : MetricStream V N K d δ Z D₀ f s)
include r

theorem basic (i : S.{u}) (hi : i ∈ O) :
    ∃ b ∈ K, pairSet i b ∈ s ∧ d.atIndex b d.e := by
  obtain ⟨b,hb,e⟩ := (r.selected.1.2 _ hi).1
  obtain ⟨_,_,_,_,o,z,t,_⟩ := ((r.selected.2 _ hi _ hb).mp e).1
  exact ⟨_,hb,e,_,o,z,t⟩

theorem cofinal (g : d.Laws V K) (u : Compatible V N d δ Z)
    (o : U ∈ d.opens) (e : d.e ∈ U) :
    ∃ i ∈ O, ∀ b ∈ K, pairSet i b ∈ s → ∀ x, d.atIndex b x → x ∈ U := by
  obtain ⟨n,k,hn,a⟩ := u.localBase _ o _ e
  refine ⟨_,N.mem k,fun b hb edge x hx => ?_⟩
  obtain ⟨q,hq,eq,_,_,w,_,z⟩ := ((r.selected.2 _ (N.mem k) b hb).mp edge).1
  obtain ⟨l,hl,dl,v⟩ := z _ ((g.inOpen w).mp hx)
  have hq' : q.Equiv (rad N 1 k) := (r.steps.2 _ (N.mem k) _ hq).mp eq
  exact a _ (g.basicPoint hx).2 ⟨l,hl,dl,(u.cuts _ _ _ dl).upper 1 k n k hn
    (Nat.mul_le_mul_right _ hn) ((PSet.Mem.congr_left hq').mp v)⟩

theorem separates (g : d.Laws V K) (u : Compatible V N d δ Z) (p : Reads H h d) :
    H.allPts h fun x => H.allPts h fun y => H.close O K h s x y → x.Equiv y := by
  intro x _ px y _ py close
  have hx := (p.pt _).mp px
  have hy := (p.pt _).mp py
  by_contra ne
  obtain ⟨_,o,_,_,x',y',dis⟩ := g.hausdorff hx hy ne
  obtain ⟨_,_,_,q,xw,e,m⟩ := g.continuous (g.right x hx) o x'
  obtain ⟨i,hi,small⟩ := r.cofinal g u q e
  obtain ⟨b,hb,edge,near⟩ := close _ hi
  obtain ⟨z,hz,mul⟩ := (p.near g).mp near
  exact dis y (m x xw z (small b hb edge z hz) y mul) y'

end MetricStream

theorem Reads.separating (p : Reads H h d) (c : Frame V m) (C : Coding V O K Rl)
    (ord : PresentedOrdinal K ι) (g : d.Laws V K) (u : Compatible V N d δ Z) :
    H.separating C h d.e := by
  obtain ⟨s,hs,_,_,r⟩ := selectStream c C ord g u
  refine ⟨s,hs,fun i hi => ?_,r.separates g u p⟩
  obtain ⟨b,hb,e,t⟩ := r.basic i hi
  exact ⟨b,hb,e,(p.basic _ _).mpr t⟩

end IU1795.Ordinary.Normalize
end
