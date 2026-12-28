import TreeReadback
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

open IU11121.Forcing IU11121.Extension Cross StemCode
namespace Reading
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}
variable {π τ ρ₀ δ₀ γ₀ : V.obj}

/-- A condition has to meet the original candidate's dense sets. -/
def Master (V : ZFCModel.{0}) (P L A q : V.obj) :=
  V.mem q P ∧ ∀ D, V.mem D A → DenseOn V P L D →
    ∀ p, V.mem p P → V.atPair L p q →
      ∃ z, V.mem z A ∧ V.mem z D ∧ Bank13B2.common V P L p z

theorem master_hits (M : Presentation O) (w : Master V M.carrier M.edges A q)
    (g : Generic O G) (h : q ∈ G) : Hits V M.carrier M.edges A G := by
  intro D m k
  obtain ⟨U,t⟩ := V.cut M.carrier (push A (push D (V.env M.edges)))
    (fun s => ∃ z, V.mem z (s 1) ∧ V.mem z (s 2) ∧ V.atPair (s 3) (s 0) z)
    (by int16410)
  obtain ⟨p,b,l|l⟩ := g.ground U
  · obtain ⟨_,y,u,v,e⟩ := (t _).mp l
    exact ⟨_,g.weaker _ b _ ((M.edge _ _).mp e),u,v⟩
  obtain ⟨x,_,f,r⟩ := g.directed _ b _ h
  obtain ⟨y,i,j,z,d,e,a⟩ := w.2 _ m k x ((M.valid _).mpr r.1) ((M.edge _ _).mpr r)
  exact (l z (((M.edge _ _).mp e).trans f) ((t _).mpr ⟨d,y,i,j,a⟩)).elim

theorem master_iff [Countable V.obj] (M : Presentation O) (h : O.valid q) :
    Master V M.carrier M.edges A q ↔
      ∀ {G : Set V.obj}, Generic O G → q ∈ G → Hits V M.carrier M.edges A G := by
  refine ⟨fun w _ g k => master_hits M w g k,?_⟩
  intro t
  refine ⟨(M.valid _).mpr h,?_⟩
  intro D m k p i j
  obtain ⟨G,g,l⟩ := generate O ((M.valid _).mp i)
  obtain ⟨y,r,a,b⟩ := t g (g.weaker _ l _ ((M.edge _ _).mp j)) D m k
  obtain ⟨z,_,u,v⟩ := g.directed _ l _ r
  exact ⟨_,a,b,z,(M.valid _).mpr u.1,(M.edge _ _).mpr u,(M.edge _ _).mpr v⟩

theorem master_direct (M : Presentation (tripleOrder W)) (h : Direct W A q) :
    Master V M.carrier M.edges A q := by
  refine ⟨(M.valid _).mpr h.1,?_⟩
  intro D i k p _ l
  obtain ⟨x,a,b,r,u,v⟩ := h.2 _ i (dense_triples M k) p ((M.edge _ _).mp l)
  exact ⟨_,a,b,r,(M.valid _).mpr u.1,(M.edge _ _).mpr u,(M.edge _ _).mpr v⟩
end Reading

end IU13B2.Dyadic.InternalTree
