import IU13BSupportFailure

namespace IU13B1.Supports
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


/-- Each graph entry of a condition can be witnessed separately. -/
def Occurs (V : ZFCModel.{0}) (G : Set V.obj) (x : V.obj) :=
  ∃ p ∈ G, V.mem x p

theorem active_entry (sys : System V P L T D φ ψ)
    (g : Generic (internalOrder sys.iter.orderOn) G)
    (s₀ : Cross.Stage V P L T D Q R a) (m : Mounted s₀ X Y U H)
    (A₀ : Stock (s₀.world g)) (h : Occurs V G (V.ordered a v)) :
    (s₀.before g).name v ∈ s₀.active g A₀ := by
  obtain ⟨p,hp,pv⟩ := h
  obtain ⟨d,pr⟩ := prefix_exists V p (V.succ a)
  have dG := (support_test sys g (g.valid _ hp)).mp hp a ⟨v,pv⟩ d pr
  have dR := (s₀.right _).mpr ⟨g.valid _ dG,prefix_early pr⟩
  obtain ⟨_,_,_,tab,_,_,_⟩ := m.evaluated g A₀
  exact s₀.active_name g A₀ tab ⟨dG,dR⟩
    ((restrict_pair pr _ _).mpr ⟨pv,(V.mem_succ _ _).mpr (.inr rfl)⟩)

theorem entries (sys : System V P L T D φ ψ)
    (g : Generic (internalOrder sys.iter.orderOn) G) (hp : V.mem p P) :
    p ∈ G ↔ ∀ x, V.mem x p → Occurs V G x := by
  refine ⟨fun m _ h => ⟨_,m,h⟩,fun h => Classical.byContradiction fun n => ?_⟩
  obtain ⟨i,hi,_,x,d,px,xG,pr,nd⟩ := first_failure sys g hp n
  obtain ⟨Q,c⟩ := cut_exists V P i
  obtain ⟨R,k⟩ := cut_exists V P (V.succ i)
  obtain ⟨s₀,_,_,_,_,m⟩ := mount sys hi c k
  obtain ⟨A₀⟩ := stock_exists (s₀.world g)
  have dR := (k _).mpr ⟨prefix_condition sys.iter hp
    (ord_mem V.laws.omegaTwo_spec.1.1 s₀.next) pr,prefix_early pr⟩
  have sub : V.sub i (V.succ i) := fun _ b => (V.mem_succ _ _).mpr (.inl b)
  obtain ⟨_,_,_,_,test,_,_⟩ := m.evaluated g A₀
  apply nd
  exact ((test d x dR ((Bank13B2.shorten pr sub).mpr px)).mpr
    ⟨⟨xG,(c _).mpr ⟨g.valid _ xG,prefix_early px⟩⟩,fun _ pair =>
      active_entry sys g s₀ m A₀ (h _ ((restrict_pair pr _ _).mp pair).1)⟩).1

end IU13B1.Supports
