import CrossCoding
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

variable {P L T D Q R a p q x y b t u : M.obj} {G : Set M.obj}

open StemCode
variable {S : IU11121.Forcing.Order M.toSets} (B : Presentation S)

theorem coded_read {U b π : V.obj} (c : Copy M V U)
    (m : V.Map b V.omega U) (o : V.Onto b V.omega U) (k : Grid V π) (τ : M.obj) :
    ∃ T f r, DigitTable B M.omega τ T ∧ M.Map f M.omega (M.power B.carrier) ∧
      V.mem r (C V) ∧ Matrix V π b (c.j f) r ∧
      ∀ i, M.mem i M.omega → thin M B.carrier B.edges T i (M.app f i) ∧
        ∀ {G : Set M.obj} (g : Generic S G),
          ((extension B g).mem (check B g i) (g.name τ) ↔
            ∃ n, V.mem n V.omega ∧ Bit V π r (c.j i) n ∧ ∃ p ∈ G, V.app b n = c.j p) := by
  obtain ⟨T,f,d,v,h⟩ := antichain_digits B M.omega τ
  obtain ⟨r,l,a⟩ := matrix k b (c.j f)
  let e := c.inclusion
  have lifted := lift_map e v
  rw [e.natural] at lifted
  refine ⟨T,f,r,d,v,l,a,?_⟩
  intro i hi
  have hi' : V.mem (e.j i) V.omega := e.natural ▸ (e.mem _ _).mpr hi
  have step (n p) (hn : V.mem n V.omega) (hp : V.app b n = c.j p) :
      Bit V π r (c.j i) n ↔ M.mem p (M.app f i) := by
    apply (matrix_at m lifted a hi' hn).trans
    rw [hp,lift_app e v hi]
    exact e.mem _ _
  refine ⟨(h _ hi).1,?_⟩
  intro G g
  rw [(h _ hi).2 g]
  constructor
  · rintro ⟨p,hp,t⟩
    obtain ⟨n,hn,w⟩ := o _ ((c.range_eq _).mpr ⟨p,rfl⟩)
    exact ⟨_,hn,(step _ _ hn w).mpr t,p,hp,w⟩
  · rintro ⟨n,hn,j,p,hp,w⟩
    exact ⟨_,hp,(step _ _ hn w).mp j⟩

theorem coded_dense {U b : V.obj} (c : Copy M V U)
    (o : V.Onto b V.omega U) (g : Generic S G)
    (i : V.obj) (D : M.obj) (idD : V.app b i = c.j D)
    (d : DenseOn M B.carrier B.edges D) :
    ∃ n, V.mem n V.omega ∧ V.mem (V.app b n) (V.app b i) ∧ ∃ p ∈ G, V.app b n = c.j p := by
  obtain ⟨p,hp,t⟩ := (to_meets B g).meets D d
  obtain ⟨n,hn,w⟩ := o _ ((c.range_eq _).mpr ⟨p,rfl⟩)
  exact ⟨n,hn,by rw [idD,w,c.relation]; exact hp,p,t,w⟩

end IU13B2.Dyadic.Cross
