import RiseDomain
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

theorem activate_small [Countable V.obj] (M : Presentation O)
    (i : Describes Condition φ₀) (ord : V.Ordinal a) (st : RankStage V a H)
    (m : Pool V φ₀ M.carrier M.edges V.omega V.empty H N)
    (em : Embedded V M.carrier M.edges V.empty)
    (g : ∀ p, V.mem p M.carrier → graphCS V p) (hb : O.valid b) : ∃ w, V.atPair N w b := by
  obtain ⟨y,hy,s⟩ := m.1
  obtain ⟨G,h,_⟩ := generate O hb
  obtain ⟨W⟩ := stock_exists (extension M h)
  obtain ⟨Z⟩ := triple_presentation W
  obtain ⟨k,χ,z⟩ := large_pool M h ord st hy W Z (value_single M h i s W Z)
  obtain ⟨J,u,d,l,j⟩ := name_domain M s i z hy
  have small₀ := embed_small z g em u d l
  obtain ⟨K,c⟩ := V.cut M.carrier (push M.edges (V.env b))
    (fun s => V.atPair (s 1) (s 0) (s 2)) (by int16410)
  have co : Cone O b K := fun _ => (c _).trans ⟨fun t => (M.edge _ _).mp t.2,
    fun t => ⟨(M.valid _).mpr t.1,(M.edge _ _).mpr t⟩⟩
  have sm := z.subset small₀ (Y := K) (fun _ t => ((c _).mp t).1)
  obtain ⟨U,sub,r⟩ := refine_screen M d l hb
  obtain ⟨_,e⟩ := V.relate U (children V y) (V.env y)
    (fun s => V.atPair (s 2) (s 1) (s 0)) (by int16410)
  change V.Rel U _ _ (fun t v => V.atPair y v t) at e
  obtain ⟨F,f,w⟩ := select e (by
    intro t m
    obtain ⟨v,x⟩ := (j _).mp (sub _ m)
    exact ⟨_,child_mem x,x⟩)
  obtain ⟨v,sv,p⟩ := stitch_small z sm hy M.edges U F
  obtain ⟨_,a₀,m₀,v₀⟩ := graft M z i s hy sv sm co hb (by
    intro I gen b₀
    obtain ⟨t,m₁,t₀⟩ := selected M gen b₀ r
    have eq := (gen.members _ _).mpr ⟨_,_,m₁,w t t₀,rfl⟩
    rw [patch_value M gen r f co p m₁ t₀ eq]
    exact eq)
  exact ⟨v,(m.2 _).mpr ⟨_,a₀,m₀,v₀⟩⟩

def Activation (V : ZFCModel.{0}) (φ : Formula) (Ω o z : V.obj) :=
  ∀ Q E, Presented V Q E → ∀ a H N, V.Ordinal a → RankStage V a H →
    Pool V φ Q E o z H N → Embedded V Q E z →
    (∀ p, V.mem p Q → Body V Ω o p) → ∀ b, V.mem b Q → ∃ w, V.atPair N w b

theorem activationF (φ : Formula) : Uniform (fun M s => Activation M φ (s 0) (s 1) (s 2)) := by
  unfold Activation Embedded Presented Sets.Ordinal Sets.isTrans Decode
  repeat first | apply stageSizeF | apply poolF | apply denseF | apply bodyF
               | apply SyntaxAll.entryF | apply memF | apply eqF | apply subF | apply toF
               | apply con | apply dis | apply allF | apply exF | apply SyntaxAll.cond

theorem activated (V : ZFCModel.{0}) (i : Describes Condition φ₀) :
    Activation V φ₀ V.omegaTwo V.omega V.empty := by
  let H : ZFCModel.{0} := ⟨IU11121.Hull.small V.toSets,IU11121.Hull.laws V.toSets V.laws⟩
  have c : Countable H.obj := Set.countable_range (fun i => IU11121.Hull.run V.toSets i 0)
  obtain ⟨φ,h⟩ := activationF φ₀
  let s := push H.omegaTwo (push H.omega (H.env H.empty))
  apply (h V (fun i => (s i).val)).mp
  apply (IU11121.Hull.holds V.toSets φ s).mp
  apply (h H s).mpr
  intro P E r a X N q st m u g b hb
  obtain ⟨O,M,rfl,rfl⟩ := SyntaxAll.realize r
  exact activate_small M i q st m u g ((M.valid _).mp hb)

end IU13B2.Dyadic.InternalTree.Rise
