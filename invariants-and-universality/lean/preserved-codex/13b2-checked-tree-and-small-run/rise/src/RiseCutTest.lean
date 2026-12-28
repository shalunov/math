import RiseResolveAll
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}

open Reading
variable {π τ₀ : V.obj} {forms : List Formula}

variable {Γ Γ₀ Γ₁ Ω₀ Ω₁ Φ₀ Φ₁ Δ Ξ : V.obj}

variable {A₁ A₂ F₁ F₂ U₁ U₂ E₁ E₂ T₁ T₂ d₁ d₂ w₁ w₂ : V.obj}

variable {W₀ W₁ W₂ W₃ W₄ W₅ W₆ W₇ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ : V.obj}

variable {V₁ V₂ D₂ α₁ α₂ σ₀ σ₁ : V.obj}

open BinaryNames
variable {W' : ZFCModel.{0}} {F' : W'.obj} {e : Inclusion V W'}

variable {K' E' : ZFCModel.{0}} {ι' : Inclusion V K'} {ν' : Inclusion V E'} {j' : Inclusion K' E'}

variable {A' : Stock V} {B' : V.Map f (C V) (C V)}


def ThroughSupport (V : ZFCModel.{0}) (G : Set V.obj) (p : V.obj) :=
  ∀ a, support V p a → ∀ d, Bank13B2.Prefix V p (V.succ a) d → d ∈ G

theorem covers_cuts (it : Iteration V P L T D₀)
    (gen : Generic (internalOrder it.orderOn) G) (h : ThroughSupport V G p) :
    ∃ q ∈ G, CompatibleCuts V P L p q := by
  obtain ⟨B,b⟩ := V.cut P (push P (push L (V.env p)))
    (fun s => ∃ a i d, support V (s 3) a ∧ i = V.succ a ∧ Bank13B2.Prefix V (s 3) i d ∧
      ¬ Bank13B2.common V (s 1) (s 2) (s 0) d) (by
      unfold support Bank13B2.Prefix Bank13B2.common
      repeat first | apply D.succEq | apply D.atPair | apply D.atom | apply D.orderedEq
                   | apply D.iff | apply D.every | apply D.both | apply D.some | apply D.neg)
  change ∀ z, V.mem z B ↔ V.mem z P ∧ ∃ a i d, support V p a ∧ i = V.succ a ∧
    Bank13B2.Prefix V p i d ∧ ¬ Bank13B2.common V P L z d at b
  obtain ⟨q,k,j|j⟩ := gen.ground B
  · obtain ⟨_,a,_,d,m,rfl,pr,l⟩ := (b _).mp j
    obtain ⟨r,w,y,z⟩ := gen.directed _ k _ (h _ m _ pr)
    exact (l ⟨r,gen.valid _ w,y.2.2,z.2.2⟩).elim
  refine ⟨q,k,?_⟩
  intro a m d pr z i x
  exact Classical.byContradiction fun l => j _ ⟨i,gen.valid _ k,x⟩
    ((b _).mpr ⟨i,a,_,d,m,rfl,pr,l⟩)

theorem support_test (sys : System V P L T D₀ φ₀ ψ₀)
    (gen : Generic (internalOrder sys.iter.orderOn) G) (p₀ : V.mem p P) :
    p ∈ G ↔ ThroughSupport V G p := by
  have it := sys.iter
  constructor
  · intro h a w d pr
    obtain ⟨_,_,v,z⟩ := it.supports _ p₀
    obtain ⟨d₀,l,_⟩ := it.projections.restrict _ (next_coord (v _ ((z _).mp w))) _ _ p₀ pr
    exact gen.weaker _ h _ ⟨p₀,d₀,l⟩
  intro h
  obtain ⟨q,k,w⟩ := covers_cuts it gen h
  obtain ⟨B,b⟩ := V.cut P (push L (V.env p))
    (fun s => V.atPair (s 1) (s 0) (s 2)) (by int16410)
  change ∀ r, V.mem r B ↔ V.mem r P ∧ V.atPair L r p at b
  obtain ⟨r,m,e|e⟩ := gen.ground B
  · exact gen.weaker _ m _ ⟨gen.valid _ m,p₀,((b _).mp e).2⟩
  obtain ⟨s,i,y,z⟩ := gen.directed _ k _ m
  obtain ⟨t,t₀,l,d⟩ := common_of_cuts sys p₀ (q := s) (gen.valid _ i)
    (fun _ a _ c _ j u => w _ a _ c _ j
      (it.transitive _ _ _ j (gen.valid _ i) (gen.valid _ k) u y.2.2))
  exact (e _ ⟨t₀,gen.valid _ m,it.transitive _ _ _ t₀ (gen.valid _ i)
    (gen.valid _ m) d z.2.2⟩ ((b _).mpr ⟨t₀,l⟩)).elim

end IU13B2.Dyadic.InternalTree.Rise
