import IU13BHullDecisions

namespace IU13B1.Hulls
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


def Normal (V : ZFCModel.{0}) (P L A R U : V.obj) :=
  V.Rel A P U (fun x p => ∃ q, V.mem q P ∧ V.atPair R x q ∧ V.atPair L p q)

theorem Normal.lower (l : Normal V P L A R U) (o : OrderOn V P L)
    (a₀ : V.mem x A) (k : V.mem p P) (i : V.mem q P)
    (e : V.atPair L q p) (h : V.atPair U x p) : V.atPair U x q := by
  obtain ⟨r,m,u,b⟩ := (l.2 _ _ a₀ k).mp h
  exact (l.2 _ _ a₀ i).mpr ⟨r,m,u,o.transitive _ _ _ i k m e b⟩

theorem Normal.canonical (l : Normal V M.carrier M.edges A R U) (g : Generic Ω G) :
    Pull V A U G = Pull V A R G := by
  have m := to_meets M g
  ext x
  constructor
  · rintro ⟨a₀,p,i,z⟩
    obtain ⟨q,b,e,n⟩ := (l.2 _ _ a₀ (m.inside _ i)).mp z
    exact ⟨a₀,_,m.weak _ _ i b n,e⟩
  rintro ⟨a₀,p,i,z⟩
  have k := m.inside _ i
  exact ⟨a₀,p,i,(l.2 _ _ a₀ k).mpr ⟨p,k,z,(graph_order M).refl _ k⟩⟩

theorem restrict_rows (l : Normal V M.carrier M.edges A R U)
    (d₀ : Resolves V M.carrier M.edges A U B) (g : Generic Ω G)
    (s : V.sub B H) (h : Hits V M.carrier M.edges H G) :
    Pull V A U (Reading.Trace V H G) = Pull V A R G := by
  rw [← l.canonical g]
  have m := to_meets M g
  ext x
  constructor
  · rintro ⟨a₀,p,⟨_,i⟩,z⟩
    exact ⟨a₀,p,i,z⟩
  rintro ⟨a₀,p,i,z⟩
  obtain ⟨D,u,d,k⟩ := d₀ x a₀
  obtain ⟨q,j,b,w⟩ := h D (s _ u) d
  refine ⟨a₀,q,⟨b,j⟩,(k _ w).resolve_right ?_⟩
  intro n
  obtain ⟨t,c,e,f⟩ := m.directed _ _ i j
  exact n _ (m.inside _ c) f (l.lower (graph_order M) a₀ (m.inside _ i) (m.inside _ c) e z)

end IU13B1.Hulls
