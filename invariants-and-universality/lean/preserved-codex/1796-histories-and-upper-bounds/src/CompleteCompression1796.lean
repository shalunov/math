import CompleteLengths1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R S A d σ w f g : M.obj} (G J E : GroupCode M)

def Compressed (Q R S A f g w σ d : M.obj) :=
  ∃ E : GroupCode M, ∃ τ θ e t z,
    M.AtMost E.carrier M.K ∧ NormSpace E Q R f g w τ e ∧ Definite E Q e ∧
    SignedAction E Q R S τ θ ∧
    (∀ a x, M.mem a S → M.mem x E.carrier →
      M.app e (joinVal M θ a x) = joinVal M g (M.app A a) (M.app e x)) ∧
    CutComplete E e ∧ LocalNorm E Q R f e t z ∧ Metrizable E t ∧ WeightLE E t M.K ∧
    ReceivesLengths G E Q R σ τ d e ∧ ReceivesSigned G E Q R S σ θ d e

theorem complete_compression (gch : M.GCH) (small : Below M R)
    (src : NormSpace G Q R f g w σ d) (signed : SignedLine M Q R S) (absolute : Magnitude M S R A) :
    Compressed G Q R S A f g w σ d := by
  obtain ⟨D,ρ,_,b,_,_,card,m,sep,_,_,_,_,_,v,_⟩ :=
    isometric_compression G gch small src signed absolute
  obtain ⟨E,τ,e,t,z,sz,h,a,k,o,y,i,l⟩ := complete_lengths D gch card m sep
  obtain ⟨θ,p⟩ := signed_action E signed h.action
  have u : ReceivesLengths G E Q R σ τ d e := by
    intro J α n s r q input
    obtain ⟨j,x⟩ := v J α n s r q input
    exact x.comp D J E r l
  refine ⟨E,τ,θ,e,t,z,sz,h,a,p,p.absolute E signed absolute h.action h.norm h.homogeneous,
    k,o,metrizable_gauge E o.2.1,y,u,?_⟩
  intro J α β n s r sa q input
  obtain ⟨j,x⟩ := u J α n s r q input
  exact ⟨j,x.signed J E signed sa p r,fun _ _ hx hy => x.distance J E hx hy⟩

def MidpointTest (d f p σ a x y : M.obj) :=
  ClarksonCuts M f p (M.app d x) (M.app d y)
    (M.app d (joinVal M σ a (G.prod x y)))
    (M.app d (joinVal M σ a (G.prod x (G.inverse y))))

theorem LinearCopy.midpoint {a h e θ : M.obj} (l : LinearCopy G E R σ θ d e h)
    (r : Action G R σ) (ha : M.mem a R) {x y : M.obj}
    (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) (f p : M.obj) :
    MidpointTest E e f p θ a (M.app h x) (M.app h y) ↔ MidpointTest G d f p σ a x y := by
  have m := l.embedding.1
  have iy := inverse_mem G hy
  have p1 := product_mem G hx hy
  have p2 := product_mem G hx iy
  unfold MidpointTest
  rw [l.length _ hx,l.length _ hy,← morph_inverse G E m hy,← m.2.2 _ _ hx hy,← m.2.2 _ _ hx iy,
    ← l.scalar _ _ ha p1,← l.scalar _ _ ha p2,l.length _ (r.mem G ha p1),l.length _ (r.mem G ha p2)]


end IU1796.History
