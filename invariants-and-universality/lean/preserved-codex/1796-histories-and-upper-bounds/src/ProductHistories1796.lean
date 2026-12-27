import GroupAtoms1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G : GroupCode M) {d : M.obj}

/-- Small history data for the whole structure. Names remember all
    predicates in F, including the actual atom sections in B. -/
structure Histories (d V B F N : M.obj) : Prop where
  counted : Counted M V B
  language : Atoms G d V B
  extendsAtoms : M.sub B F
  calculus : Calculus M G.carrier V F
  small : Below M F
  labels : Alphabet M G.carrier F N
  bound : M.AtMost N M.K

theorem histories (gch : M.GCH) (d : M.obj) : ∃ V B F N, Histories G d V B F N := by
  obtain ⟨V,v⟩ := M.map_space M.omega G.carrier
  obtain ⟨B,b,t,a⟩ := atomic_family G d v
  obtain ⟨F,s,j,c⟩ := semantic_hull gch v ((omega_below M).mono b.2) t b.1
  obtain ⟨N,n⟩ := alphabet M G.carrier F
  exact ⟨V,B,F,N,b,a,s,c,j,n,n.size gch j⟩

def Decorated (M : ZFCModel.{0}) (κ Y : M.obj) (cl : GroupCode M → Prop) :=
  ∃ J : GroupCode M, ∃ s r, ProductModel J M.K Y s r ∧ cl J ∧
    M.AtMost J.carrier κ ∧ WeightLE J s κ ∧
    (∀ (H : GroupCode M) t, Metrizable H t → WeightLE H t M.K → cl H →
      M.AtMost H.carrier M.K ∧ Receives H J t s) ∧
    ∃ V B F N, Histories J r V B F N

theorem decorate (gch : M.GCH) {κ Y : M.obj} {cl : GroupCode M → Prop}
    (b : Stage M M.K κ Y cl) : Decorated M κ Y cl := by
  obtain ⟨J,s,r,p,c,sz,w,h⟩ := b
  exact ⟨J,s,r,p,c,sz,w,fun H t a u e =>
    ⟨ground_size H gch a u,h H t a u e⟩,histories J gch r⟩

theorem product_histories (M : ZFCModel.{0}) (gch : M.GCH) :
    M.IsAleph M.omegaOne M.K ∧
    ∃ κ Q Z T C B, M.Next M.K κ ∧ M.Equinum (M.power M.K) κ ∧
    Roster M M.K Q Z T ∧ Together M M.K Q Z T C ∧ AbelianRoster M Z B ∧
    Decorated M κ Z (fun _ => True) ∧ Decorated M κ B Abelian ∧
    ∀ W, WordSystem M W → ∃ V, LawRoster M Z W V ∧ Decorated M κ V (fun H => Satisfies H W) := by
  obtain ⟨spec,κ,Q,Z,T,C,B,n,e,r,t,a,j,k,u⟩ := positive_product_stage M gch
  refine ⟨spec,κ,Q,Z,T,C,B,n,e,r,t,a,decorate gch j,decorate gch k,?_⟩
  intro W hw
  obtain ⟨V,v,h⟩ := u _ hw
  exact ⟨V,v,decorate gch h⟩

end IU1796.History
