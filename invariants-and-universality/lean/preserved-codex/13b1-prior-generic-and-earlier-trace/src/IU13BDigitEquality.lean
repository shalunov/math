import IU13BDigitTape

namespace IU13B1.Digit
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
open IU13B1.Sparse IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective.Candidate
open IU11121.Forcing.Syntax
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 4000000
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ l g o z₀ : M.obj}
open IU13B1.Motion IU13B1.Supports IU13B1.TraceName
variable {L : Presentation P} {a₀ e₀ p₀ z₁ u₀ v₀ x₀ b₀ : M.obj} {yes : Bool} {θ : Formula}

def Echoes (M : ZFCModel.{0}) (C E D b j : M.obj) :=
  ∀ p, M.mem p C → ∃ k, k = rawPairName M p j j ∧
    Demand M E D p (fun q => Affirms M E D q b k)

theorem upEchoes (M : ZFCModel.{0}) (C E D b j : Nat) :
    Up M (fun s => Echoes M (s C) (s E) (s D) (s b) (s j)) := by
  unfold Echoes
  apply Up.all
  · apply Up.guard (atom M 0 (C+1))
    apply Up.some
    apply Up.both (upPair M 0 1 (j+2) (j+2))
    apply upDemand
    exact upAffirms M (E+4) (D+4) 0 (b+4) 2
  exact fun _ tr _ m _ k => tr _ (m C) _ (not_imp.mp k).1

theorem Echoes.value (a : Echoes M C E D b j) (l : Local M C E D G)
    (k : Visible ι I G) (h : p ∈ G) :
    interpret N I (ι.j b) = interpret N I (ι.j j) := by
  obtain ⟨_,rfl,d⟩ := a _ (l.valid _ h)
  obtain ⟨q,t,u⟩ := l.hit h d
  have y := yes_value l k t u
  rw [Sparse.pair k h] at y
  exact ((N.laws.pair_spec _ _ _).mp y).elim id id

theorem echoes [Countable M.obj] (L : Presentation P)
    (eq : ∀ {G}, ∀ g : Generic P G, g.name b = g.name j) :
    Echoes M L.carrier L.edges (M.power L.carrier) b j := by
  intro p _
  refine ⟨_,rfl,?_⟩
  apply demand (ordered L)
  · obtain ⟨φ,z,_⟩ := upAffirms M 1 2 0 3 4
    let s := push L.edges (push (M.power L.carrier) (push b (M.env (rawPairName M p j j))))
    exact ⟨φ,s,fun i => (z (push i s)).symm⟩
  intro q e
  have l := (L.edge _ _).mp e
  obtain ⟨G,g,m⟩ := generate P l.1
  have i : g.mem (g.name b) (g.name (rawPairName M p j j)) := by
    rw [eq g,raw_pair L g (g.weaker _ m _ l)]
    exact ((extension L g).laws.pair_spec (g.name j) (g.name j) (g.name j)).mpr (.inl rfl)
  obtain ⟨r,n,w⟩ := (holds_mem L g b _).mp i
  obtain ⟨t,_,v,z⟩ := g.directed _ m _ n
  exact ⟨t,(L.edge _ _).mpr v,(mirrors (ordered L)).mpr (lower_mem L w z)⟩

end IU13B1.Digit
