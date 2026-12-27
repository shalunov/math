import IU13BOGraph

/-! Internal dependent choice on the unranked part produces a coded
descending chain. In its absence the common graph is a total ranking. -/
noncomputable section
namespace IU13B.Outer
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor IU13B.Search ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M} {g : Ground}
variable {X R F : Z}

def Chain (X R : Z) (c : ℕ → Z) :=
  (∀ i, c i ∈ X) ∧ ∀ i, pair (c i) (c (i+1)) ∈ R

def Ranking (M X R F : Z) :=
  ExactGraph M X R F ∧ ∀ x ∈ X, ∃ z ∈ M, pair x z ∈ F

namespace Syntax
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E
local notation "allm" => IUActualGroundForcing.Membership.A
def unranked : Formula := negation (good (bound 0) (bound 1) (bound 2)) 3
theorem unranked_ok : unranked.Scoped 3 := by decide
end Syntax

theorem all_ranked (sep : Separates g.M) (rep : Replaces g.M)
    (mx : X ∈ g.M) (mr : R ∈ g.M)
    (stop : ∀ c, seqCode c ∈ g.M → Chain X R c → False) :
    ∀ x ∈ X, Ranked g.M X R x := by
  have cv : Params g.M [R,X] := cons (cons (by simp [Params]) mx) mr
  have u : DecisionFormula.Separate g.M X (fun z => ¬ Ranked g.M X R z) :=
    cut g.P g.B sep _ cv _ Syntax.unranked_ok mx
  obtain ⟨D,md,d⟩ := u
  intro x hx
  by_contra bad
  have q := (d x (g.P.down mx hx)).mpr ⟨hx,bad⟩
  have serial' : ∀ i ∈ omegaSet, ∀ z ∈ D, ∃ y ∈ D, pair i (pair z y) ∈ prod omegaSet R := by
    intro i hi z hz
    obtain ⟨k,h⟩ := (d _ (g.P.down md hz)).mp hz
    by_contra no
    apply h
    apply ranked_of_children sep rep mx mr k
    intro y hy e
    by_contra p
    exact no ⟨_,(d _ (g.P.down mx hy)).mpr ⟨hy,p⟩,pair_mem_prod.mpr ⟨hi,e⟩⟩
  have m := (g.B.checkFragment g.P).prod g.U.omega_mem mr
  obtain ⟨c,mc,_,l,r⟩ := g.U.dc D md _ m x q serial'
  exact stop c mc ⟨fun i => ((d _ (g.P.down md (l i))).mp (l i)).1,
    fun i => (pair_mem_prod.mp (r i)).2⟩

theorem ranking_mem (sep : Separates g.M) (rep : Replaces g.M)
    (mx : X ∈ g.M) (mr : R ∈ g.M)
    (stop : ∀ c, seqCode c ∈ g.M → Chain X R c → False) :
    ∃ F ∈ g.M, Ranking g.M X R F := by
  obtain ⟨F,mf,p⟩ := rank_graph sep rep mx mr
  refine ⟨F,mf,p,fun x hx => ?_⟩
  obtain ⟨z,mz,r⟩ := all_ranked sep rep mx mr stop x hx
  exact ⟨z,mz,(p _ hx _ mz).mpr r⟩

theorem decreases (P : InternalForcing M) (p : Ranking M X R F) {x y z w : Z}
    (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ M) (hw : w ∈ M)
    (i : pair x z ∈ F) (j : pair y w ∈ F) (h : pair x y ∈ R) : w ∈ z := by
  obtain ⟨t,ht,k⟩ := (rank_partial P p.1 _ hx _ hz i).1 y hy h
  have u := P.down hz ht
  have eq := value_unique P hy hw ((p.1 _ hy _ hw).mp j) u ((p.1 _ hy _ u).mp k)
  rwa [eq]

theorem no_descent (f : ℕ → Z) (h : ∀ i, f (i+1) ∈ f i) : False := by
  have k (z : Z) : ∀ i, f i ≠ z := by
    induction z using ZFSet.inductionOn with
    | _ z ih =>
      rintro i rfl
      exact ih _ (h i) (i+1) rfl
  exact k _ 0 rfl

theorem no_chain (P : InternalForcing M) (p : Ranking M X R F) (c : ℕ → Z)
    (h : Chain X R c) : False := by
  choose f mf t using fun i => p.2 (c i) (h.1 i)
  exact no_descent f fun i =>
    decreases P p (h.1 i) (h.1 _) (mf i) (mf _) (t i) (t _) (h.2 i)

end IU13B.Outer
