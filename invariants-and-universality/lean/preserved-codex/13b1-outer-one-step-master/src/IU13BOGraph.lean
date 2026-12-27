import IU13BOValues

/-! Replacement assembles all certified pairs at once. The graph of these
pairs is itself a partial ranking. No collection of proof objects is used. -/
noncomputable section
namespace IU13B.Outer
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor IU13B.Search ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M} {g : Ground}
variable {X R F x z : Z}

def ExactGraph (M X R F : Z) :=
  ∀ x ∈ X, ∀ z ∈ M, pair x z ∈ F ↔ ValueAt M X R x z

theorem rank_graph (sep : Separates g.M) (rep : Replaces g.M) (mx : X ∈ g.M)
    (mr : R ∈ g.M) : ∃ F ∈ g.M, ExactGraph g.M X R F := by
  have cv : Params g.M [R,X] := cons (cons (by simp [Params]) mx) mr
  have h : DecisionFormula.Separate g.M X (Ranked g.M X R) :=
    cut g.P g.B sep _ cv _ Syntax.domain_ok mx
  obtain ⟨D,md,d⟩ := h
  have total (x) (hx : x ∈ D) :
      ∃! p, p ∈ g.M ∧ ∃ z ∈ g.M, ValueAt g.M X R x z ∧ p = pair x z := by
    have m := g.P.down md hx
    obtain ⟨a,z,mz,r⟩ := (d x m).mp hx
    refine ⟨_,⟨(g.B.checkFragment g.P).pair m mz,z,mz,r,rfl⟩,?_⟩
    rintro _ ⟨_,t,mt,u,rfl⟩
    rw [value_unique g.P a mt u mz r]
  have result : ∃ F ∈ g.M, ∀ p ∈ g.M, p ∈ F ↔
      ∃ x ∈ D, ∃ z ∈ g.M, ValueAt g.M X R x z ∧ p = pair x z :=
    replace_eval g rep cv _ Syntax.graph_ok md total
  obtain ⟨F,mf,f⟩ := result
  refine ⟨_,mf,fun x hx z hz => ?_⟩
  have m := g.P.down mx hx
  rw [f _ ((g.B.checkFragment g.P).pair m hz)]
  constructor
  · rintro ⟨y,_,t,_,r,e⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact r
  · intro r
    exact ⟨x,(d _ m).mpr ⟨hx,z,hz,r⟩,z,hz,r,rfl⟩

theorem rank_partial (P : InternalForcing M) (p : ExactGraph M X R F) :
    Partial M X R F := by
  intro x hx z hz h
  obtain ⟨a,b⟩ := value_rule hx hz ((p _ hx _ hz).mp h)
  constructor
  · intro y hy e
    obtain ⟨t,ht,u⟩ := a y hy e
    exact ⟨t,ht,(p _ hy _ (P.down hz ht)).mpr u⟩
  · intro t ht
    obtain ⟨y,hy,e,u⟩ := b t ht
    exact ⟨y,hy,e,(p _ hy _ (P.down hz ht)).mpr u⟩

theorem install_value (mx : X ∈ g.M) (mf : F ∈ g.M) (p : Partial g.M X R F)
    (hx : x ∈ X) (hz : z ∈ g.M) (l : Rule X R F x z) : ValueAt g.M X R x z := by
  have b := g.B.checkFragment g.P
  have mu := b.union mf (b.singleton (b.pair (g.P.down mx hx) hz))
  refine ⟨_,mu,?_,mem_union.mpr (.inr (mem_singleton.mpr rfl))⟩
  intro y hy t ht h
  have r : Rule X R F y t := by
    rcases mem_union.mp h with u | u
    · exact p _ hy _ ht u
    · obtain ⟨rfl,rfl⟩ := pair_inj.mp (mem_singleton.mp u)
      exact l
  constructor
  · intro w hw e
    obtain ⟨a,ha,v⟩ := r.1 w hw e
    exact ⟨_,ha,mem_union.mpr (.inl v)⟩
  · intro a ha
    obtain ⟨w,hw,e,v⟩ := r.2 a ha
    exact ⟨_,hw,e,mem_union.mpr (.inl v)⟩

namespace Syntax
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E
local notation "allm" => IUActualGroundForcing.Membership.A
def children : Formula := member (op (bound 1) (bound 2)) (bound 0) 3
theorem children_ok : children.Scoped 3 := by decide
end Syntax

theorem ranked_of_children (sep : Separates g.M) (rep : Replaces g.M)
    (mx : X ∈ g.M) (mr : R ∈ g.M) (hx : x ∈ X)
    (all : ∀ y ∈ X, pair x y ∈ R → Ranked g.M X R y) : Ranked g.M X R x := by
  have cv : Params g.M [x,R] := cons (cons (by simp [Params]) mr) (g.P.down mx hx)
  have c : DecisionFormula.Separate g.M X (fun y => pair x y ∈ R) :=
    cut g.P g.B sep _ cv _ Syntax.children_ok mx
  obtain ⟨D,md,d⟩ := c
  have total (y) (hy : y ∈ D) : ∃! t, t ∈ g.M ∧ ValueAt g.M X R y t := by
    obtain ⟨a,e⟩ := (d _ (g.P.down md hy)).mp hy
    obtain ⟨t,mt,r⟩ := all y a e
    exact ⟨t,⟨mt,r⟩,fun u h => value_unique g.P a h.1 h.2 mt r⟩
  have params : Params g.M [R,X] := cons (cons (by simp [Params]) mx) mr
  have result : ∃ z ∈ g.M, ∀ t ∈ g.M, t ∈ z ↔ ∃ y ∈ D, ValueAt g.M X R y t :=
    replace_eval g rep params _ Syntax.value_ok md total
  obtain ⟨z,mz,zval⟩ := result
  obtain ⟨F,mf,f⟩ := rank_graph sep rep mx mr
  refine ⟨z,mz,install_value mx mf (rank_partial g.P f) hx mz ?_⟩
  constructor
  · intro y hy e
    obtain ⟨t,mt,r⟩ := all y hy e
    have m := (d _ (g.P.down mx hy)).mpr ⟨hy,e⟩
    exact ⟨_,(zval _ mt).mpr ⟨y,m,r⟩,(f _ hy _ mt).mpr r⟩
  · intro t ht
    have m := g.P.down mz ht
    obtain ⟨y,u,r⟩ := (zval _ m).mp ht
    obtain ⟨a,e⟩ := (d _ (g.P.down md u)).mp u
    exact ⟨y,a,e,(f _ a _ m).mpr r⟩

end IU13B.Outer
