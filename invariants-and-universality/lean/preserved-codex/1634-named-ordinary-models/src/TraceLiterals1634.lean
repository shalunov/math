import ContinuationArithmetic1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {V T x y u v t c b i j n d z : ZFSet.{u}}

theorem tuple_eq {k w} (h : tuple i j n = tuple d k w) : i = d ∧ j = k ∧ n = w :=
  ⟨(pair_inj.mp h).1,pair_inj.mp (pair_inj.mp h).2⟩

theorem lit_decode (f : IsFunc (prod V omega) digits T)
    (l : RealRow T x u) (r : RealRow T y v)
    (e : Lit omega digits ∅ one u v (tuple i j d))
    (a : AtCoord M ∅ one (pair x y) i z) (p : pair (pair z j) n ∈ T) : n = d := by
  have aux {w s} (a : RealRow T w s) (k : j ∈ omega) (t : d ∈ digits)
      (h : j ∈ s ↔ d = one) (p : pair (pair w j) n ∈ T) : n = d := by
    have eq := (a _ k).symm.trans h
    by_cases e : d = one
    · exact (func_single f p (eq.mpr e)).trans e.symm
    have m := (pair_mem_prod.mp (f.1 p)).2
    rcases mem_pair.mp (show n ∈ ({∅,one} : ZFSet.{u}) from m) with rfl|rfl
    · exact ((mem_pair.mp (show d ∈ ({∅,one} : ZFSet.{u}) from t)).resolve_right e).symm
    exact (e (eq.mp p)).elim
  obtain ⟨k,h,o,m,h'⟩ := e
  obtain ⟨w,_,a⟩ := a
  rcases h' with ⟨s,t⟩|⟨s,t⟩ <;> obtain ⟨rfl,rfl,rfl⟩ := tuple_eq s
  · rcases a with ⟨_,e⟩|⟨e,_⟩
    · exact aux l h m t ((pair_inj.mp e).1.symm ▸ p)
    exact (zero_ne_one e).elim
  rcases a with ⟨e,_⟩|⟨_,e⟩
  · exact (zero_ne_one e.symm).elim
  exact aux r h m t ((pair_inj.mp e).2.symm ▸ p)

theorem avoid_misses (f : IsFunc (prod V omega) digits T)
    (l : RealRow T x u) (r : RealRow T y v)
    (s : b ⊆ T) (a : Avoid M ∅ one b (pair x y) c) :
    ¬Hit omega digits ∅ one c u v := by
  intro h
  obtain ⟨i,_,j,_,d,_,m,_,_,z,_,_,ne,p⟩ := a
  exact ne (lit_decode f l r (h _ m) z (s p))

def RecordedLit (M t b a : ZFSet.{u}) :=
  ∃ i ∈ M, ∃ j ∈ M, ∃ e ∈ M, e = pair j one ∧ a = pair i e ∧
    ∃ z ∈ M, AtCoord M ∅ one t i z ∧ ∃ k ∈ M, k = pair z j ∧ pair k one ∈ b

def Plays (M t b c : ZFSet.{u}) :=
  ∀ a ∈ M, a ∈ c → RecordedLit M t b a

theorem plays_mono {b'} (w : Plays M t b c) (s : b ⊆ b') : Plays M t b' c := by
  intro a m h
  obtain ⟨_,i,_,j,_,e,k,u,_,z,v,_,l,p,q⟩ := w _ m h
  exact ⟨_,i,_,j,_,e,k,u,_,z,v,_,l,p,s q⟩

include B in
theorem plays_hit (l : RealRow T x u) (r : RealRow T y v)
    (s : b ⊆ T) (a : Plays M (pair x y) b c) (k : c ∈ cyls M) :
    Hit omega digits ∅ one c u v := by
  intro z t
  obtain ⟨i,_,j,_,_,_,rfl,rfl,z,_,q,_,_,rfl,w⟩ := a _ (B.transitive (fin_mem.mp k).2.1 t) t
  have h := (pair_mem_prod.mp (pair_mem_prod.mp ((fin_mem.mp k).1 t)).2).1
  refine ⟨j,h,one,one_digit,?_⟩
  obtain ⟨_,_,⟨rfl,e⟩|⟨rfl,e⟩⟩ := q
  · exact Or.inl ⟨rfl,iff_of_true ((l _ h).mpr ((pair_inj.mp e).1.symm ▸ s w)) rfl⟩
  exact Or.inr ⟨rfl,iff_of_true ((r _ h).mpr ((pair_inj.mp e).2.symm ▸ s w)) rfl⟩

end IU1634.Internal
