import RiseFiberMaster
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

def Fails (V : ZFCModel.{0}) (R L a A q x : V.obj) :=
  ∃ X r, V.mem X A ∧ DenseOn V R L X ∧ V.mem r R ∧ V.atPair L r q ∧
    Bank13B2.Prefix V r a x ∧ ¬ ∃ y, V.mem y A ∧ V.mem y X ∧ Bank13B2.common V R L r y

theorem dFails (V : ZFCModel.{0}) (R L a A q x : Nat) :
    V.D (fun s => Fails V (s R) (s L) (s a) (s A) (s q) (s x)) := by
  unfold Fails DenseOn Bank13B2.Prefix Bank13B2.common
  int16410

include σ₀ h₀

theorem to_ground (f : Fiber V a R I q v) (d : Bank13B2.Prefix V q a y) (o : y ∈ I)
    (r : Local V R L a A q I) :
    ∃ z b, V.mem z R ∧ V.atPair L z q ∧ V.atPair z a v ∧ Bank13B2.Prefix V z a b ∧
      b ∈ I ∧ V.atPair L b y ∧ Reading.Master V R L A z := by
  obtain ⟨Z,c⟩ := V.cut Q (push R (push L (push a (push A (V.env q)))))
    (fun s => Fails V (s 1) (s 2) (s 3) (s 4) (s 5) (s 0)) (by apply dFails)
  change ∀ x, V.mem x Z ↔ V.mem x Q ∧ Fails V R L a A q x at c
  obtain ⟨x,j,h|h⟩ := (σ₀.before h₀).ground Z
  · obtain ⟨_,X,u,t,k,m,e,g,n⟩ := (c _).mp h
    exact (n (r _ t k _ m e ⟨x,j,g⟩)).elim
  obtain ⟨b,k,bx,by'⟩ := (σ₀.before_meets h₀).directed _ _ j o
  obtain ⟨_,_,w,rfl,t⟩ := ((σ₀.it.conditions _).mp ((σ₀.right _).mp f.1).1).2 _ _ f.2.1
  have a₁ := (σ₀.left _).mp k.2
  obtain ⟨z,u,e,pr,l⟩ := append_value σ₀.it σ₀.here a₁.1 a₁.2
    (strengthen_t σ₀.it σ₀.here σ₀.left o.2 k.2 by' (equal_prefix w d ▸ t))
  have z₁ := (σ₀.right _).mpr ⟨u,e⟩
  have zq := ordered_last σ₀ f z₁ pr l d by' (.inl rfl)
  refine ⟨_,_,z₁,zq,l,pr,k,by',z₁,?_⟩
  intro D i m p p₀ pz
  by_contra no
  obtain ⟨w,pr'⟩ := prefix_exists V p a
  have p₁ := ((σ₀.right _).mp p₀).1
  have ord := ord_mem V.laws.omegaTwo_spec.1.1 σ₀.here
  have w₀ := prefix_condition σ₀.it p₁ ord pr'
  have w₁ := (σ₀.left _).mpr ⟨w₀,prefix_early pr'⟩
  have wb := (σ₀.it.order _ _ w₀ a₁.1).mpr (both_prefixes ord pr' pr ((σ₀.it.order _ _ p₁ u).mp pz))
  have wx := (cut_order σ₀.it.orderOn σ₀.left).transitive _ _ _ w₁ k.2 j.2 wb bx
  exact h w ⟨w₁,j.2,wx⟩ ((c _).mpr ⟨w₁,D,p,i,m,p₀,σ₀.it.transitive _ _ _ p₁ u
    ((σ₀.right _).mp f.1).1 pz zq,pr',no⟩)

end IU13B2.Dyadic.InternalTree.Rise
