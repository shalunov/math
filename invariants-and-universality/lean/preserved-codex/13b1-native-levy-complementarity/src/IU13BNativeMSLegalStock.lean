import IU13BNativeMSBankReadback

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def LegalRankNode (M : ZFCModel.{0}) (Y D w i a : M.obj) :=
  M.mem i w ∧
  (∃ X, M.atPair Y i X ∧ M.mem a X) ∧
  ∀ j, (M.mem j i ∨ j = i) → TowerSubTest M D j a

def LegalRankEdge (M : ZFCModel.{0}) (x y : M.obj) :=
  ∃ i j a b, x = M.ordered j b ∧ y = M.ordered i a ∧ M.mem i j ∧ M.sub a b

theorem actual_legal_rank_stock {Y V D : M.obj}
    (ym : M.Map Y M.omega V) :
    ∃ N R,
      (∀ i a, M.mem (M.ordered i a) N ↔ LegalRankNode M Y D M.omega i a) ∧
      (∀ x, M.mem x N → ∃ i a, x = M.ordered i a ∧ LegalRankNode M Y D M.omega i a) ∧
      M.Rel N N R (LegalRankEdge M) := by
  obtain ⟨P,p⟩ := M.cartesian M.omega (M.sUnion V)
  obtain ⟨N,n⟩ := M.cut P (push Y (push D (M.env M.omega)))
    (fun s => ∃ i a, s 0 = M.ordered i a ∧ LegalRankNode M (s 1) (s 2) (s 3) i a)
    (by unfold LegalRankNode TowerSubTest; sets16410)
  change ∀ x, M.mem x N ↔ M.mem x P ∧ ∃ i a,
    x = M.ordered i a ∧ LegalRankNode M Y D M.omega i a at n
  obtain ⟨R,r⟩ := M.relate N N (M.env N) (fun s => LegalRankEdge M (s 0) (s 1))
    (by unfold LegalRankEdge; sets16410)
  change M.Rel N N R (LegalRankEdge M) at r
  refine ⟨N,R,fun i a => ?_,fun x xn => ((n x).mp xn).2,r⟩
  constructor
  · intro e
    obtain ⟨_,j,b,z,c⟩ := (n _).mp e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) z
    exact c
  · intro e
    have iw := e.1
    obtain ⟨X,yx,ax⟩ := e.2.1
    have xV := (map_at ym yx) ▸ (ym.2 _ iw).1
    exact (n _).mpr ⟨(p _).mpr ⟨_,_,iw,(M.laws.union_spec _ _).mpr ⟨_,xV,ax⟩,rfl⟩,
      _,_,rfl,e⟩

end IU13B1.Large
