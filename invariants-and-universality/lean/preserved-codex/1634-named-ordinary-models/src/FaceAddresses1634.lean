import FaceNumbers1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t L : ZFSet.{u}}

structure Addresses (M c : ZFSet.{u}) (A : Fin 4 → ZFSet.{u}) : Prop where
  mem : ∀ i, A i ∈ M
  covers : ∀ e ∈ quads c, ∃ i, ∃ n ∈ omega, pair e n ∈ A i
  unique : ∀ i e z r n, pair e r ∈ faceGraph c i → pair z r ∈ faceGraph c i →
    pair e n ∈ A i → pair z n ∈ A i → e = z

include B in
theorem face_addresses (v : Levels M l a b c t) : ∃ A, Addresses M c A := by
  obtain ⟨L,d⟩ := face_cover B v
  have hc := v.third.1
  have k := (v.steps B).2.2.square B
  have rm := B.space.prod hc (B.space.prod hc hc)
  have rank := k.rank (B.space.prod hc B.nat)
    (k.mul B hc B.nat (B.idBound hc) (k.omega_le B))
  obtain ⟨E,em,F,fm,h,j⟩ := B.numbers hc rm d.mem rank d.count
  let A := fun i => relation (quads c) omega (IndexedFace M L F i)
  have num {e r s} (a : e ∈ quads c) (b : r ∈ triples c) (g : s ∈ c) (t : pair r s ∈ L)
      (i : Fin 4) (f : ∀ n, Stamp M L F n r s → IndexedFace M L F i e n) :
      ∃ i, ∃ n ∈ omega, pair e n ∈ A i := by
    obtain ⟨u,p,_⟩ := h.2 r b
    obtain ⟨l,q,_⟩ := j r b u p
    obtain ⟨n,_,w⟩ := q _ (B.transitive hc g) g t
    have hn := (pair_mem_prod.mp (l w)).2
    exact ⟨i,n,hn,rel_mem.mpr ⟨a,hn,f n ⟨t,u,B.transitive em (pair_mem_prod.mp (h.1 p)).2,p,w⟩⟩⟩
  have tri {x y z} (u : x ∈ c) (v : y ∈ c) (t : z ∈ c) :
      tuple x y z ∈ triples c := pair_mem_prod.mpr ⟨u,pair_mem_prod.mpr ⟨v,t⟩⟩
  have idx (i) {x y z w} (a : x ∈ c) (b : y ∈ c) (r : z ∈ c) (s : w ∈ c) (n) :=
    indexed_iff B (L := L) (F := F) (n := n) i (B.transitive hc a) (B.transitive hc b)
      (B.transitive hc r) (B.transitive hc s)
  refine ⟨A,fun i => indexed_mem B hc d.mem fm i,?_,?_⟩
  · intro e u
    obtain ⟨x,a,p,bp,rfl⟩ := mem_prod.mp u
    obtain ⟨y,b,q,rq,rfl⟩ := mem_prod.mp bp
    obtain ⟨z,r,w,s,rfl⟩ := mem_prod.mp rq
    rcases d.covers _ a _ b _ r _ s with l|l|l|l
    · exact num u (tri b r s) a l 0 (fun n => (idx 0 a b r s n).mpr)
    · exact num u (tri a r s) b l 1 (fun n => (idx 1 a b r s n).mpr)
    · exact num u (tri a b s) r l 2 (fun n => (idx 2 a b r s n).mpr)
    exact num u (tri a b r) s l 3 (fun n => (idx 3 a b r s n).mpr)
  intro i e e' t n p q r s
  obtain ⟨_,tc,x,xa,y,ya,z,za,w,wa,rfl,rfl⟩ := rel_mem.mp p
  obtain ⟨_,_,u,ua,v,va,k,ka,l,la,rfl,g⟩ := rel_mem.mp q
  obtain ⟨_,f,_,m,a⟩ := (idx i xa ya za wa n).mp (rel_mem.mp r).2.2
  obtain ⟨_,f',_,m',a'⟩ := (idx i ua va ka la n).mp (rel_mem.mp s).2.2
  rw [← g] at m'
  rw [func_single h m' m] at a'
  have dm {x y z w} (x' : x ∈ c) (y' : y ∈ c) (z' : z ∈ c) (w' : w ∈ c) :
      dropped i x y z w ∈ M := by
    apply B.transitive hc
    match i with
    | 0 => exact x'
    | 1 => exact y'
    | 2 => exact z'
    | 3 => exact w'
  exact dropped_inj i g ((j _ tc _ m).2.2 _ (dm xa ya za wa) _ (dm ua va ka la)
    _ (B.transitive B.nat (rel_mem.mp r).2.1) a a')

end IU1634.Internal
