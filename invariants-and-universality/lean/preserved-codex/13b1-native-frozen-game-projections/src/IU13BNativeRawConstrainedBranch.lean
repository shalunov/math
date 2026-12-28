import IU13BNativeRawConstrainedWords

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8500000

open IU16410 IU16410.ZFCModel
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate

namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}} {F π i q T m n u v b₀ Q : M.obj}

def RawTableBranch (M : ZFCModel.{0}) (T a b : M.obj) :=
  ∀ k, M.mem k M.omega → ∃ a₀ s, M.sub a₀ k ∧ same M k a a₀ ∧
    M.Map s k M.omega ∧ M.sub s b ∧ M.atPair T (M.ordered k a₀) s

def RawConstrainedSupport (M : ZFCModel.{0}) (π i T m n u v b₀ : M.obj) :=
  ∃ a b, real M a ∧ M.Map b M.omega M.omega ∧ RawOverwriteBits M π i m n u v a ∧
    M.sub b₀ b ∧ RawTableBranch M T a b

private theorem inherited_sub {b b' n : M.obj}
    (m : M.Map b n M.omega) (m' : M.Map b' n M.omega) (s : M.sub b b') : b = b' := by
  apply map_eq m m'
  exact fun i hi => (map_at m' (s _ (m.2 _ hi).2)).symm

private theorem bits_unique' {x n a c : M.obj}
    (s : M.sub a n) (t : M.sub c n) (a₀ : same M n x a) (c₀ : same M n x c) : a = c :=
  M.laws.ext _ _ fun _j =>
    ⟨fun h => (c₀ _ (s _ h)).mp ((a₀ _ (s _ h)).mpr h),
      fun h => (a₀ _ (t _ h)).mp ((c₀ _ (t _ h)).mpr h)⟩

theorem passingWords_branch_iff (w : words M F) (pair : Pairing M q)
    (b₀m : M.Map b₀ n M.omega) (nw : M.mem n M.omega) (mw : M.mem m M.omega)
    (grid : Grid M π) (h : PassingWords M F π i q T m n u v b₀ Q) :
    PassBranch M Q ↔ RawConstrainedSupport M π i T m n u v b₀ := by
  constructor
  · rintro ⟨c,cm,good⟩
    obtain ⟨a,b,dec⟩ := tape_decode pair cm
    have pass (k : M.obj) (kw : M.mem k M.omega) :
        ∃ a₀ b₁, M.sub a₀ k ∧ same M k a a₀ ∧ M.Map b₁ k M.omega ∧ M.sub b₁ b ∧
          M.atPair T (M.ordered k a₀) b₁ ∧ ObservedGuard M π i m n u v b₀ k a₀ b₁ := by
      obtain ⟨s,sm,su,sq⟩ := good _ kw
      obtain ⟨_,l,lw,lm,test⟩ := (h _).mp sq
      have kl : M.sub k l := fun j hj => (pair_domain lm (sm.2 _ hj).2).1
      obtain ⟨a₀,b₁,part⟩ := partial_tape_decode pair sm
      obtain ⟨a_eq,b_sub⟩ := partial_tape_of_full pair kw cm sm su part dec
      obtain ⟨tab,guard⟩ := test _ _ _ _ kw kl sm (fun _ x => x) part
      exact ⟨a₀,b₁,part.1,a_eq,part.2.1,b_sub,tab,guard⟩
    refine ⟨a,b,dec.1,dec.2.1,⟨?_,?_⟩,?_,?_⟩
    · intro j jm nonrow
      obtain ⟨a₀,_,_,ab,_,_,_,guard⟩ := pass _ mw
      exact (guard.1 _ jm jm nonrow).trans (ab _ jm).symm
    · intro j k jn addr
      obtain ⟨_,prd,map,_⟩ := grid
      have kw : M.mem k M.omega := (pair_domain map (address_iff.mp addr)).2
      obtain ⟨a₀,_,_,ab,_,_,_,guard⟩ := pass _ (M.laws.infinity.1.2 _ kw)
      have top : M.mem k (M.succ k) := (M.mem_succ _ _).mpr (.inr rfl)
      exact (guard.2.1 _ _ top jn addr).trans (ab _ top).symm
    · intro j hj
      obtain ⟨i,ni,rfl⟩ := b₀m.1 _ hj
      obtain ⟨_,b₁,_,_,_,sub,_,guard⟩ := pass _ nw
      exact sub _ (guard.2.2 _ _ ni hj)
    · intro k kw
      obtain ⟨a₀,b₁,asub,ab,bm,bs,tab,_⟩ := pass _ kw
      exact ⟨a₀,b₁,asub,ab,bm,bs,tab⟩
  · rintro ⟨a,b,ar,bm,guard,hb,table⟩
    obtain ⟨c,cm,dec⟩ := tape_encode pair ar bm
    refine ⟨c,cm,?_⟩
    intro k kw
    obtain ⟨s,sm,sub⟩ := restrict_map cm (M.omega_ord.1 _ kw)
    refine ⟨s,sm,sub,(h _).mpr ⟨(w _).mpr ⟨k,kw,sm⟩,k,kw,sm,?_⟩⟩
    intro j t a₀ b₁ jw _ tm ts part
    have tc : M.sub t c := fun p hp => sub _ (ts _ hp)
    obtain ⟨ab,bb⟩ := partial_tape_of_full pair jw cm tm tc part dec
    obtain ⟨a',b',asub,ab',bm',bs',tab⟩ := table j jw
    have aa : a₀ = a' := bits_unique' part.1 asub ab ab'
    have bEq : b₁ = b' := by
      apply map_eq part.2.1 bm'
      intro i hi
      exact (map_at bm (bb _ (part.2.1.2 _ hi).2)).symm.trans
        (map_at bm (bs' _ (bm'.2 _ hi).2))
    refine ⟨aa.symm ▸ bEq.symm ▸ tab,?_,?_,?_⟩
    · intro k kj km no
      exact (guard.1 _ km no).trans (ab _ kj)
    · intro i k kj ni adr
      exact (guard.2 _ _ ni adr).trans (ab _ kj)
    · intro i j' ij edge
      exact (map_at bm (hb _ edge)) ▸ (map_at bm (bb _ (part.2.1.2 _ ij).2)) ▸ (part.2.1.2 _ ij).2

end IU13B1.NativeProjection
