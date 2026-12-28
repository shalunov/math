import IU13BSkipMatrix

namespace IU13B1.Skipped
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

open IU13B1.Prior

open IU13B1.Gap

open IU13B1.PairedCuts
variable {B₁ D₀ g₁ h : V.obj}

open IU13B1.HullDecisions IU13B1.Motion
variable {A₀ : Stock V} {C' a' p' q' : V.obj}

open IU13B.ModelBT.Wadge.Rank
variable {A₂ B₂ C₂ D₂ X₂ Y₂ t₂ U₂ P₂ L₂ T₂ : W'.obj} {e : Inclusion V W'}

variable {g : V.obj}


theorem project {bad : V.obj → Prop} (p : Grid V π) (event : Rise.Event V bad)
    (spec : ∀ x y, real V x → real V y →
      (V.atPair X x y ↔ ∃ z, real V z ∧ ∀ r, real V r → Inputs V π x y z r → ¬ bad r)) :
    SigmaTwo V X := by
  obtain ⟨T,B,tp,g⟩ := cantor_events V
  obtain ⟨D,w,v⟩ := event
  obtain ⟨A,c,f,rc⟩ := Candidate.reader tp g ((borel_equiv tp g).mpr w)
  obtain ⟨S,s⟩ := refute_matrix V π A c f
  refine ⟨S,?_,?_⟩
  · intro x y a b hx hy ma mb m
    obtain ⟨n,hn,h⟩ := refute_local p ma mb ((s _ _ _ _ hx hy ma mb).mp m)
    refine ⟨n,hn,?_⟩
    intro x' y' a' b' hx' hy' ma' mb' r q l o
    exact (s _ _ _ _ hx' hy' ma' mb').mpr (h _ _ _ _ ma' mb' r q l o)
  intro x y hx hy
  rw [spec x y hx hy]
  constructor
  · rintro ⟨z,_,avoid⟩
    obtain ⟨a,ma,la⟩ := Prepare.characteristic V z
    refine ⟨a,ma,fun b mb => (s _ _ _ _ hx hy ma mb).mpr ?_⟩
    exact (refute_iff p rc ma la).mpr (fun r hr i d => avoid r hr i ((v _ hr).mp d)) _ mb
  rintro ⟨a,ma,h⟩
  obtain ⟨z,u⟩ := V.cut V.omega (push a (V.env V.empty))
    (fun s => V.atPair (s 1) (s 0) (s 2)) (by int16410)
  change ∀ n, V.mem n z ↔ V.mem n V.omega ∧ V.atPair a n V.empty at u
  have l (n) (hn : V.mem n V.omega) : V.mem n z ↔ V.app a n = V.empty :=
    ⟨fun m => map_at ma ((u _).mp m).2,fun e => (u _).mpr ⟨hn,e ▸ (ma.2 _ hn).2⟩⟩
  refine ⟨z,(V.laws.power_spec _ _).mpr (fun i m => ((u _).mp m).1),?_⟩
  intro r hr i d
  exact (refute_iff p rc ma l).mp (fun b mb => (s _ _ _ _ hx hy ma mb).mp (h b mb)) r hr i ((v _ hr).mpr d)

end IU13B1.Skipped
