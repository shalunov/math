import PermJoinMerge
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
open IU16410 Classical
noncomputable section
universe u
namespace IU874.PermJoin
variable {M : Sets.{u}} (z : ZF M)
variable {C I J a b G H U K L δ F Q X Y P W R S Z E d f : M.obj}
variable {x y g h q r w o p t : M.obj}

open IU823FO
variable {T o' : M.obj}

/-- This graph is constructed for every internal test relation, regardless of
machine facts. The default lives in the output quotient. -/
theorem internal_splicer (z : ZF M) (h : M.mem E Y) (C R b U K L δ Q X T : M.obj) :
    ∃ f, M.Map f T Y ∧ ∀ t, M.mem t T → ∀ o, M.mem o Y →
      Record M C R b U K L δ Q X t o →
      (∀ o', M.mem o' Y → Record M C R b U K L δ Q X t o' → o' = o) →
      M.app f t = o :=
  default_graph z h (rel:=Record M C R b U K L δ Q X)
    (dRecord C R b U K L δ Q X (V.root (Link.carrier z)).up (V.last _)) T

def Descends (M : Sets.{u}) (C J b U K L δ Q X f : M.obj) : Prop :=
  ∀ q, M.mem q Q → ∀ p, M.mem p X →
    ∀ x, M.mem x p → ∀ r, M.mem r q → ∀ y, tuple M C J y →
      Together M C b U K L δ x r y → M.mem y (M.app f (M.ordered q p))

include z
theorem descent (hc : maps M M.omega M.two C) (dd : doubling M d)
    (ml : MachineLaws M C d) (cr : CodesRed M C R)
    (hi : KF M I) (hj : KF M J)
    (ag : action M C I a G) (ah : action M C J b H)
    (dg : Diagram M I J G H U K L δ) (ind : Induced M H K L F)
    (hx : Quotient M C I G X) (hq : Quotient M C L F Q) (hy : Quotient M C J H Y)
    (ht : product M Q X T) (ey : M.mem E Y) :
    ∃ f, M.Map f T Y ∧ Descends M C J b U K L δ Q X f ∧
      ∀ q, M.mem q Q → ∀ p, M.mem p X → ∀ o, M.mem o Y →
        (M.app f (M.ordered q p) = o ↔
          ∃ x r y, M.mem x p ∧ M.mem r q ∧ M.mem y o ∧ Together M C b U K L δ x r y) := by
  obtain ⟨f,hf,spec⟩ := internal_splicer z ey C R b U K L δ Q X T
  obtain ⟨_,_,_,af⟩ := z.induced_action ah dg.marked dg.rest ind
  have get (q) (m : M.mem q Q) (p) (n : M.mem p X) (o) (a' : M.mem o Y) :=
    (record_pair (C:=C) (R:=R) (b:=b) (K:=K) (U:=U) (δ:=δ) (L:=L) (o:=o) z m n).trans
      (splice_iff z cr ah.1 dg hx hq hy m n a')
  have step (q) (m : M.mem q Q) (p) (n : M.mem p X) (o) (a' : M.mem o Y)
      (x r y) (u : M.mem x p) (v : M.mem r q) (w : M.mem y o)
      (k : Together M C b U K L δ x r y) : M.app f (M.ordered q p) = o := by
    refine spec _ ((ht _).mpr ⟨_,_,m,n,rfl⟩) _ a'
      ((get _ m _ n _ a').mpr ⟨x,r,y,u,v,w,k⟩) ?_
    intro o' a'' h'
    obtain ⟨x',r',y',u',v',w',k'⟩ := (get _ m _ n _ a'').mp h'
    obtain ⟨_,hg,e⟩ := readback z ml hi hj ag ah dg ind hx hq m n u u' v v' k k'
    exact (same_class z hj ah hy a' a'' w w' hg e).symm
  refine ⟨f,hf,?_,?_⟩
  · intro q m p n x u r v y yt k
    obtain ⟨o,ho⟩ := z.orbit_exists ah yt
    have a' := (hy _).mpr ⟨y,yt,ho⟩
    have w := ZF.orbit_self ah yt ho
    rw [step q m p n o a' x r y u v w k]
    exact w
  · intro q m p n o a'
    constructor
    · intro e
      obtain ⟨x,u⟩ := has_rep ag hx n
      obtain ⟨r,v⟩ := has_rep af hq m
      obtain ⟨y,yt,k⟩ := assemble z hc dd ml cr hi ah.1 dg (orbit_tuple hx n u) (orbit_tuple hq m v)
      obtain ⟨o',ho⟩ := z.orbit_exists ah yt
      have a'' := (hy _).mpr ⟨y,yt,ho⟩
      have w := ZF.orbit_self ah yt ho
      have eq := e.symm.trans (step q m p n o' a'' x r y u v w k)
      exact ⟨x,r,y,u,v,eq.symm ▸ w,k⟩
    · rintro ⟨x,r,y,u,v,w,k⟩
      exact step q m p n o a' x r y u v w k

end IU874.PermJoin
