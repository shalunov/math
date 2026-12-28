import IU13BOverlapFirst

namespace IU13B1.Overlap
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short

open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}

open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}

variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}


open IU13B1.BranchLift
variable (sys : System V P L T D φ ψ)
    (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g))
variable {Y₀ V₀ ρ₀ p₀ c₀ : (s₀.world g).obj}
  (k₀ : Cut V P d J) (d₀ : V.mem d V.omegaTwo) (i : V.mem a d)
  (v' : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀)
  (v₀ : Carrier (checkInclusion s₀.site (s₀.before g)) R a (segment V G Q) V₀)
  (m : Mounted s₀ X Y U H) (link : Link s₀ g A₀ V₀ ρ₀)
variable {Z' F' : Set (s₀.world g).obj}

include v₀ link m in
theorem graph_at
    (z : Generic (internalOrder (tail_order _ (cut_order s₀.it.orderOn k₀) v')) Z')
    (y : Generic (tripleOrder A₀) F')
    (eq : Pull (s₀.world g) V₀ ρ₀ F' = Motion.View (s₀.world g) V₀ Z')
    {f' : (s₀.world g).obj}
    (graph : GraphName (Cross.graph (tail_order _ (cut_order s₀.it.orderOn k₀) v'))
      ((checkInclusion s₀.site (s₀.before g)).j a) (filterObj s₀.site (s₀.before g))
      ((checkInclusion s₀.site (s₀.before g)).j R) f') 
    {x' y' : (s₀.world g).obj} (hx : real (s₀.world g) x') (hy : real (s₀.world g) y') :
    let B := Cross.graph (tail_order _ (cut_order s₀.it.orderOn k₀) v')
    let b := factor_first y
    (extension B z).atPair (z.name f') (check B z x') (check B z y') ↔
      (Ext b).atPair (IU13B2.Dyadic.F b) (ck b x') (ck b y') := by
  intro B b
  let e := checkInclusion s₀.site (s₀.before g)
  rw [graph z _ _ hx hy,f_bit]
  constructor
  · rintro ⟨p,hp,j⟩
    obtain ⟨r,s',rfl⟩ := (v' _).mp (z.valid _ hp)
    obtain ⟨l,u,c,d',slot,name,pair⟩ := (slot_iff s₀ g r x' y').mp j
    have h : e.j r ∈ Pull (s₀.world g) V₀ ρ₀ F' := by
      rw [eq]
      exact ⟨(v₀ _).mpr ⟨_,⟨l,s'.2⟩,rfl⟩,hp⟩
    obtain ⟨u₀,c',m',w⟩ := h
    have h' := y.weaker _ m' _ ((link _ u₀ _ (y.valid _ m')).mp w u slot)
    rw [name] at h'
    exact ⟨_,projects y h',pair⟩
  rintro ⟨p,⟨u,⟨c,hc⟩,hu⟩,pair⟩
  obtain ⟨r,t,b₀,t₀,slot,name⟩ := place s₀ g A₀ m (y.valid _ hc)
  have yp := (v₀ _).mpr ⟨r,⟨b₀,t₀.2⟩,rfl⟩
  have mem : e.j r ∈ Pull (s₀.world g) V₀ ρ₀ F' := by
    refine ⟨yp,_,hc,(link _ yp _ (y.valid _ hc)).mpr ?_⟩
    intro w kv
    obtain rfl := ((s₀.it.conditions _).mp t₀.1).1.2.1 _ _ _ kv slot
    rw [name]
    exact IU11121.Forcing.self (y.valid _ hc)
  rw [eq] at mem
  exact ⟨_,mem.2,(slot_iff s₀ g r x' y').mpr ⟨b₀,t,u,c,slot,name,hu.2.2 _ pair⟩⟩

end IU13B1.Overlap
