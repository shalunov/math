import IU13BMountCurrentCopyPayoff
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000

/-- The type reply precedes the ordinary move. Its raw slot is always
the empty digit and is replaced only by the following raw action. -/
def TypeEdge (M : ZFCModel.{0}) (Ranked Types Arity Sub High Cap zero key post : M.obj) :=
  ∃ h y pkt n l k t u w s q j i,
    key = M.ordered h y ∧ post = M.ordered h pkt ∧ q = M.ordered t u ∧ y = M.ordered l q ∧
    M.atPair Ranked h pkt ∧ RoundFields M pkt n l k t u w zero s ∧
    (∀ a, M.mem a j ↔ M.mem a k ∨ a = k) ∧
    (∀ a, M.mem a i ↔ M.mem a j ∨ a = j) ∧
    M.mem w Types ∧ M.atPair Arity w i ∧ M.atPair Sub w u ∧ M.atPair High w j ∧ M.atPair Cap w j

theorem type_graph (b : GStarAtoms M) (Ranked J Z : M.obj) :
    ∃ E, M.Rel J Z E (TypeEdge M Ranked b.types b.arity b.subtype b.high b.cap M.empty) := by
  exact M.relate J Z (push Ranked (push b.types (push b.arity (push b.subtype
    (push b.high (push b.cap (M.env M.empty)))))))
    (fun q => TypeEdge M (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) (q 8) (q 0) (q 1))
    (by unfold TypeEdge RoundFields; sets16410)

theorem type_edge (b : GStarAtoms M) (Ranked key post : M.obj) :
    TypeEdge M Ranked b.types b.arity b.subtype b.high b.cap M.empty key post ↔
    ∃ h, ∃ r : GStarRound M, key = M.ordered h (IITriple M r.l r.t r.u) ∧
      post = M.ordered h (IU13B2.Dyadic.InternalTree.Loom.packet r) ∧ M.atPair Ranked h (IU13B2.Dyadic.InternalTree.Loom.packet r) ∧
      r.x = M.empty ∧ GStarI b r := by
  constructor
  · rintro ⟨h,y,pkt,n,l,k,t,u,w,s,q,j,i,hk,hp,rfl,rfl,rk,
      ⟨_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,jk,ij,ok⟩
    have je := M.laws.ext j (M.succ k) fun a => (jk a).trans (M.mem_succ _ _).symm
    have ie := M.laws.ext i (M.succ j) fun a => (ij a).trans (M.mem_succ _ _).symm
    subst i j
    exact ⟨h,⟨n,l,k,t,u,w,M.empty,s⟩,hk,hp,rk,rfl,ok⟩
  rintro ⟨h,r,rfl,rfl,rk,zero,ok⟩
  refine ⟨h,_,_,r.n,r.l,r.k,r.t,r.u,r.w,r.s,_,M.succ r.k,M.succ (M.succ r.k),
    rfl,rfl,rfl,rfl,rk,?_,M.mem_succ _ ,M.mem_succ _,ok⟩
  rw [←zero]
  exact ⟨_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Policies
end Arena
end IU13B1.Neeman
