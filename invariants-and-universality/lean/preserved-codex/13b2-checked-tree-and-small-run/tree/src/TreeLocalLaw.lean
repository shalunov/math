import TreeCoherent
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open IU11121.Forcing IU11121.Extension IU11121.Forcing.Syntax
namespace SyntaxAll

open Cross
variable {O : IU11121.Forcing.Order V.toSets} (B : Presentation O)

def Law (V : ZFCModel.{0}) (P L a T D : V.obj) :=
  (∀ p q x, V.mem p P → V.mem q P → V.atPair L q p →
    V.atPair T p (V.ordered a x) → V.atPair T q (V.ordered a x)) ∧
  Persist V P L D a ∧
  ∀ p x y z, V.mem p P → V.atPair D p (V.ordered a (V.ordered x y)) →
    V.atPair D p (V.ordered a (V.ordered y z)) → V.atPair D p (V.ordered a (V.ordered x z))

theorem transitive {φ ψ : Formula} (j : Describes Graph ψ)
    (m : Package V φ ψ B.carrier B.edges V.omega V.empty N R)
    (k : LocalTables B a N R T D₀)
    (hp : O.valid p) (i : V.atPair D₀ p (V.ordered a (V.ordered x y)))
    (l : V.atPair D₀ p (V.ordered a (V.ordered y z))) :
    V.atPair D₀ p (V.ordered a (V.ordered x z)) := by
  obtain ⟨_,_,o,b,_,r⟩ := m
  obtain ⟨u,_,f⟩ := (k.comparison _ _ _ hp).mp i
  obtain ⟨_,v,g⟩ := (k.comparison _ _ _ hp).mp l
  refine (k.comparison _ _ _ hp).mpr ⟨u,v,(interpret_iff B _ _ hp).mp ?_⟩
  exact coherent V j _ _ (presented B) _ _ _ o b r p x y z ((B.valid _).mpr hp)
    ((interpret_iff B _ _ hp).mpr f) ((interpret_iff B _ _ hp).mpr g)

theorem local_law (ord : OrderOn V P L) {φ ψ : Formula} (j : Describes Graph ψ)
    (m : Package V φ ψ (graph ord).carrier (graph ord).edges V.omega V.empty N R)
    (k : LocalTables (graph ord) a N R T D₀) : Law V P L a T D₀ := by
  refine ⟨?_,persistent_local _ k,fun _ _ _ _ => transitive (graph ord) j m k⟩
  intro p q x hp hq l i
  obtain ⟨u,f⟩ := (k.valid _ _ hp).mp i
  exact (k.valid _ _ hq).mpr ⟨u,IU11121.Forcing.monotone _ _ _ f ⟨hq,hp,l⟩⟩

theorem actual_tables (ord : OrderOn V P L) (a : V.obj) :
    ∃ N R T D, LocalTables (graph ord) a N R T D ∧ Law V P L a T D ∧
      ∀ {G : Set V.obj} (g : Generic (internalOrder ord) G) (A : Stock (extension (graph ord) g)),
        DyadicTables T D a (graph ord) g A := by
  obtain ⟨φ,i⟩ := codes Condition conditionF
  obtain ⟨ψ,j⟩ := codes Graph graphF
  obtain ⟨N,R,m⟩ := package (graph ord) φ ψ
  obtain ⟨T,D,k⟩ := localized (graph ord) a N R
  refine ⟨N,R,T,D,k,local_law ord j m k,?_⟩
  intro G g A
  obtain ⟨W,c⟩ := clean_exists A
  obtain ⟨u,v⟩ := identifies (graph ord) g i j m A W c
  exact local_realized _ k g A W u v
end SyntaxAll

end IU13B2.Dyadic.InternalTree
