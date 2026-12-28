import IU13BHullPack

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


theorem contact (M : Presentation Ω) (g : Generic Ω G) (_m : V.mem p M.carrier) :
    p ∈ G ↔ ∀ q ∈ G, Bank13B2.common V M.carrier M.edges p q := by
  constructor
  · intro i q j
    obtain ⟨r,k,u,v⟩ := g.directed _ i _ j
    exact ⟨r,(M.valid _).mpr (g.valid _ k),(M.edge _ _).mpr u,(M.edge _ _).mpr v⟩
  intro h
  obtain ⟨X,l⟩ := V.cut M.carrier (push M.edges (V.env p))
    (fun s => V.atPair (s 1) (s 0) (s 2)) (by int16410)
  obtain ⟨a,k,t|t⟩ := g.ground X
  · exact g.weaker _ k _ ((M.edge _ _).mp ((l _).mp t).2)
  obtain ⟨z,c,e,n⟩ := h _ k
  exact (t z ((M.edge _ _).mp n) ((l _).mpr ⟨c,e⟩)).elim

theorem identify (w : Setup M H A U f S b π τ d r v X Y Z₀ l₀)
    (g : Generic Ω G) (i : LocalFilter V M.carrier M.edges A G₀)
    (c : ∀ p ∈ G₀, ∀ q ∈ G, Bank13B2.common V M.carrier M.edges p q) :
    Reading.Trace V A G = G₀ ∧ Hits V M.carrier M.edges A G ∧
      ∀ j, V.mem j V.omega → (g.mem (check M g j) (g.name τ) ↔ Scan V π v (Stream V b G₀) j) := by
  have sub : G₀ ⊆ Reading.Trace V A G := fun _ l =>
    ⟨(i.inside _ l).1,(contact M g (i.inside _ l).2).mpr (c _ l)⟩
  have h : Hits V M.carrier M.edges A G := by
    intro D m d₀
    obtain ⟨z,j,a,e⟩ := i.meets _ m d₀
    exact ⟨_,(sub j).2,a,e⟩
  have eq := trace_unique (graph_order M) w.tests i
    (trace_filter (graph_order M) w.tests w.old (to_meets M g) h) sub
  refine ⟨eq.symm,h,?_⟩
  rw [eq,stream_sub w.read.domain]
  exact w.read.digit g ((w.read.test _).mpr h)

end IU13B1.Hulls
