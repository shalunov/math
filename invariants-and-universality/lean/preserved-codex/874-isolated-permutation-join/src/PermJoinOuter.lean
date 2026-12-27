import PermJoinDescent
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
variable {T T' V₀ A e N : M.obj}

include z
theorem pair_transport (hs : product M S X T') (ht : product M Q X T) (he : M.Map e S Q) :
    ∃ k, M.Map k T' T ∧ ∀ s, M.mem s S → ∀ p, M.mem p X →
      M.app k (M.ordered s p) = M.ordered (M.app e s) p := by
  let B := Link.carrier z
  let r (t v) := ∃ s p q, t = M.ordered s p ∧ M.atPair e s q ∧ v = M.ordered q p
  have dr : D (base B).up (fun t => r t.1 t.2) := by
    unfold r IU16410.Sets.atPair
    fo
  have eq (s p v) (h : r (M.ordered s p) v) : v = M.ordered (M.app e s) p := by
    obtain ⟨_,_,_,a',b',c'⟩ := h
    obtain ⟨rfl,rfl⟩ := z.orderedEq a'
    rw [z.app_eq he b']
    exact c'
  have total (t) (h : M.mem t T') : ∃ v, M.mem v T ∧ r t v := by
    obtain ⟨s,p,m,n,rfl⟩ := (hs t).mp h
    exact ⟨_,(ht _).mpr ⟨_,_,(he.2 _ m).1,n,rfl⟩,s,p,_,rfl,(he.2 _ m).2,rfl⟩
  obtain ⟨k,hk,a'⟩ := unique_graph z dr total (by
    intro t h y _ u w _ v
    obtain ⟨s,p,_,_,rfl⟩ := (hs _).mp h
    exact (eq _ _ _ v).trans (eq _ _ _ u).symm)
  exact ⟨k,hk,fun s m p n => eq s p _ (a' _ ((hs _).mpr ⟨s,p,m,n,rfl⟩))⟩

theorem tensor_read (ht : product M Q X T) (hr : Tensor M Q R X P T N)
    (hf : M.Map f T Y) (hw : Image M T N Y f W) (A : M.obj) :
    M.mem A W ↔ M.sub A Y ∧
      Large M Q R (fun q => Large M X P (fun p => M.mem (M.app f (M.ordered q p)) A)) := by
  obtain ⟨B,bs,v⟩ := z.preimage hf A
  have a' : Large M T N (fun t => M.mem (M.app f t) A) ↔ M.mem B N := by
    constructor
    · rintro ⟨D,h,e'⟩
      rw [z.subset_ext bs ((hr _).mp h).1 (fun t m => (v t m).trans (e' t m).symm)]
      exact h
    · exact fun m => ⟨B,m,v⟩
  rw [hw,a',hr,and_iff_right bs]
  exact and_congr_right fun _ => ZF.large_congr fun q m => ZF.large_congr fun p n =>
    v _ ((ht _).mpr ⟨q,p,m,n,rfl⟩)

/-- Pulling the old quotient map back to an arbitrary outer carrier preserves
all events, not just cylinders. This is the full outer integral, with P inside. -/
theorem outer_transport (ht : product M Q X T) (hf : M.Map f T Y)
    (hr : uf M Q R) (hp : uf M X P)
    (he : M.Map e S Q)
    (rk' : ∀ A, M.sub A Q → (M.mem A R ↔ Large M S V₀ (fun s => M.mem (M.app e s) A))) :
    ∃ T' k W, product M S X T' ∧ M.Map k T' Y ∧
      (∀ s, M.mem s S → ∀ p, M.mem p X →
        M.app k (M.ordered s p) = M.app f (M.ordered (M.app e s) p)) ∧
      uf M Y W ∧ prodRK M Y W S V₀ X P ∧
      ∀ A, M.mem A W ↔ M.sub A Y ∧
        Large M Q R (fun q => Large M X P (fun p => M.mem (M.app f (M.ordered q p)) A)) := by
  obtain ⟨T',hs⟩ := z.prod_exists S X
  obtain ⟨g,hg,c⟩ := pair_transport z hs ht he
  obtain ⟨k,hk,d'⟩ := z.compose hg hf
  have e' (s) (m : M.mem s S) (p) (n : M.mem p X) :
      M.app k (M.ordered s p) = M.app f (M.ordered (M.app e s) p) := by
    rw [d' _ ((hs _).mpr ⟨s,p,m,n,rfl⟩),c _ m _ n]
  obtain ⟨N,hn⟩ := z.tensor_exists Q R X P T
  obtain ⟨W,hw⟩ := z.image_exists hf N
  have a' := tensor_read z ht hn hf hw
  refine ⟨T',k,W,hs,hk,e',z.image_uf (z.tensor_uf hr hp ht hn) hf hw,
    ⟨T',k,hs,hk,?_⟩,a'⟩
  intro A sa
  obtain ⟨B,_,v⟩ := z.preimage hf A
  obtain ⟨D,ds,w⟩ := z.rows Q X P B
  have r (q) (m : M.mem q Q) : M.mem q D ↔
      Large M X P (fun p => M.mem (M.app f (M.ordered q p)) A) :=
    (w q m).trans (ZF.large_congr fun p n => v _ ((ht _).mpr ⟨q,p,m,n,rfl⟩))
  rw [a',and_iff_right sa]
  refine (z.large_iff hr ds _ r).symm.trans ((rk' _ ds).trans ?_)
  refine ZF.large_congr fun s m => (r _ (he.2 s m).1).trans (ZF.large_congr ?_)
  intro p n
  rw [e' s m p n]
end IU874.PermJoin
