import RiseStart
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

open Cross
variable (σ₀ : Cross.Stage V P L T D₀ Q R a)
variable (h₀ : Generic (internalOrder σ₀.it.orderOn) G)
variable (W₀ : Stock (σ₀.world h₀)) (t₀ : DyadicTables T D₀ a σ₀.site (σ₀.before h₀) W₀)

local notation "I" => segment V G Q

def Lift (V : ZFCModel.{0}) (Q R L a A : V.obj) :=
  ∀ p x b, V.mem p R → V.mem p A → Bank13B2.Prefix V p a x →
    V.atPair L b x → Reading.Master V Q L A b →
    ∃ q y v, V.mem q R ∧ V.atPair L q p ∧ Bank13B2.Prefix V q a y ∧
      V.mem y Q ∧ V.atPair L y b ∧ V.atPair q a v ∧ Reading.Master V R L A q

variable {φ₀ : Formula}

include σ₀
theorem countable_lift [Countable V.obj]
    (t : ∀ {G} (h : Generic (internalOrder σ₀.it.orderOn) G),
      ∃ W : Stock (σ₀.world h), DyadicTables T D₀ a σ₀.site (σ₀.before h) W)
    (k : DescribesRequest φ₀) (c : Count V A)
    (ops : Agency V φ₀ σ₀.site.carrier σ₀.site.edges a R A)
    (st : Stems V σ₀.site.carrier A) (l : Launch V Q R a A) :
    Lift V Q R L a A := by
  intro p x b i m pr bx ma
  obtain ⟨G,h,b₀⟩ := generate (internalOrder σ₀.it.orderOn) ((σ₀.left _).mp ma.1).1
  have b₁ : b ∈ segment V G Q := ⟨b₀,ma.1⟩
  have o := cut_order σ₀.it.orderOn σ₀.left
  have x₀ := prefix_condition σ₀.it ((σ₀.right _).mp i).1
    (ord_mem V.laws.omegaTwo_spec.1.1 σ₀.here) pr
  have x₁ := (σ₀.left _).mpr ⟨x₀,prefix_early pr⟩
  have j := (σ₀.before_meets h).weak _ _ b₁ x₁ bx
  have hit := Reading.master_hits σ₀.site ((master_graph o σ₀.site).mpr ma) (σ₀.before h) b₁
  obtain ⟨r,u,f,z,w⟩ := begin_fiber σ₀ t hit l i m pr j
  obtain ⟨W,e⟩ := t h
  obtain ⟨q,v,y,qf,qr,qy,yg,yb,ql⟩ := fiber_master σ₀ h W e k c ops hit st f z b₁
  obtain ⟨s,d,s₀,sq,sv,sd,dg,dy,m₀⟩ := to_ground σ₀ h qf qy yg ql
  have db := o.transitive _ _ _ dg.2 yg.2 ma.1 dy yb
  have sr := (cut_order σ₀.it.orderOn σ₀.right).transitive _ _ _ s₀ qf.1 f.1 sq qr
  exact ⟨s,d,v,s₀,w _ _ s₀ sr sd (o.transitive _ _ _ dg.2 ma.1 x₁ db bx),sd,dg.2,db,sv,m₀⟩

end IU13B2.Dyadic.InternalTree.Rise
