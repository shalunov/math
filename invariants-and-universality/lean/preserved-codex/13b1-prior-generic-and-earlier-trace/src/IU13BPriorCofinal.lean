import IU13BPriorRange

namespace IU13B1.Prior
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
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}


theorem cofinal_bound (e : Inclusion V V') (pres : e.j V.omegaOne = V'.omegaOne)
    (cf : V.Cofinality V.omegaOne d) (o : V.Ordinal d)
    {A : V'.obj} (sub : V'.sub A (e.j d)) (c : Count V' A) :
    ∃ β, V.mem β d ∧ V'.sub A (e.j β) := by
  obtain ⟨f,m,cof⟩ := cf.2.1
  have mk := lift_map e m
  obtain ⟨r,t⟩ := V'.relate A (e.j V.omegaOne) (V'.env (e.j f))
    (fun s => ∃ y, V'.atPair (s 2) (s 1) y ∧ (s 0 = y ∨ V'.mem (s 0) y)) (by int16410)
  change V'.Rel A (e.j V.omegaOne) r (fun x i =>
    ∃ y, V'.atPair (e.j f) i y ∧ (x = y ∨ V'.mem x y)) at t
  obtain ⟨g,l,u⟩ := select t (by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := (e.members _ _).mp (sub _ hx)
    obtain ⟨i,j,h⟩ := cof z hz
    refine ⟨_,(e.mem _ _).mpr j,_,(e.graph _ _ _).mpr (m.2 _ j).2,?_⟩
    exact h.imp (congrArg e.j) (e.mem _ _).mpr)
  obtain ⟨S,ss,cs,vals⟩ := count_values l c
  rw [pres] at ss
  obtain ⟨a',ha',step⟩ := bounded_cf V'.regular_one V'.laws.omegaOne_spec.1.1 ss cs
  rw [←pres] at ha'
  obtain ⟨a,ha,rfl⟩ := (e.members _ _).mp ha'
  have oa := V.laws.omegaOne_spec.1.1.1 _ ha
  obtain ⟨g₀,p⟩ := V.relate a d (V.env f) (fun s => V.atPair (s 2) (s 0) (s 1)) (by int16410)
  change V.Rel a d g₀ (fun i x => V.atPair f i x) at p
  obtain ⟨h,n,eq⟩ := select p (fun i j => ⟨_,m.2 _ (oa _ j)⟩)
  obtain ⟨Y,b,w,z⟩ := count_values n (below_one ha)
  obtain ⟨β,b₀,cap⟩ := bounded_cf cf o b w
  refine ⟨β,b₀,?_⟩
  intro x hx
  obtain ⟨i,j,hi⟩ := (e.members _ _).mp (step _ (vals x hx))
  obtain ⟨y,hy,a₀⟩ := u _ hx
  rw [←hi] at hy
  have y0 := (map_at mk hy).symm.trans (map_at mk ((e.graph _ _ _).mpr (eq _ j)))
  have bound : V'.mem y (e.j β) := y0.symm ▸ (e.mem _ _).mpr (cap _ (z _ j))
  exact a₀.elim (fun h => h.symm ▸ bound) (fun h => (ordinal_up e (ord_mem o b₀)).1 _ bound _ h)

end IU13B1.Prior
