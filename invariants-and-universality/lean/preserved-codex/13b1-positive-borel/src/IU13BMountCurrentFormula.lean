import IU13BMountCurrentProjection
import IU13BNativeRule6Assignments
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
open IU13B1.RankClock IU13B1.NativeGstar
namespace Current
variable {Clock Γ k i j m β s u v q e Z Y L N α γ b τ φ σ θ χ : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 42000000

/-- Ordinary truth condition of the formula in Definition 5.13(3).
The finite set is exactly the image of slots 1 through k. -/
def NodeAt (V : ZFCModel.{0}) (k s t h : V.obj) :=
  ∃ S u, V.atPair h V.empty S ∧
    (∀ z, V.mem z u ↔ ∃ i, V.mem i k ∧ V.atPair h (V.succ i) z) ∧
    V.mem (V.ordered (V.ordered s t) u) S

theorem slot_set (fm : M.Map f k Γ) (hm : M.Map h M.omega U)
    (tuple : NativeRule6Tuple M S f k β h) :
    ∀ z, M.mem z f ↔ ∃ i, M.mem i k ∧ M.atPair h (M.succ i) z := by
  intro z
  constructor
  · intro p
    obtain ⟨i,ik,rfl⟩ := fm.1 _ p
    exact ⟨i,ik,tuple.2.1 _ _ ik (fm.2 _ ik).2⟩
  rintro ⟨i,ik,p⟩
  rw [← map_at hm p,map_at hm (tuple.2.1 _ _ ik (fm.2 _ ik).2)]
  exact (fm.2 _ ik).2

theorem node_iff (fm : M.Map f k Γ) (hm : M.Map h M.omega U)
    (tuple : NativeRule6Tuple M S f k β h) :
    NodeAt M k s t h ↔ M.mem (M.ordered (M.ordered s t) f) S := by
  refine ⟨?_,fun a => ⟨_,_,tuple.1,slot_set fm hm tuple,a⟩⟩
  rintro ⟨S',u,hs,eq,node⟩
  obtain rfl : S = S' := (map_at hm tuple.1).symm.trans (map_at hm hs)
  obtain rfl : f = u := M.laws.ext _ _ fun z => (slot_set fm hm tuple z).trans (eq z).symm
  exact node

theorem fields (tr : M.isTrans U) (h : M.mem (M.ordered a b) U) : M.mem a U ∧ M.mem b U := by
  have p := tr _ h _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact ⟨tr _ p _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl)),
    tr _ p _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

theorem Through.tuple (run : Through M Γ S p t f)
    (tr : M.isTrans U) (su : M.mem S U) (bu : M.mem β U) (kw : M.mem k M.omega)
    (sm : M.Map s k M.two) (ss : M.sub s p) (bm : M.Map b k M.omega) (bt : M.sub b t)
    (um : M.Map u k Γ) (uf : M.sub u f) :
    M.mem u U ∧ (∀ i, M.mem i k → M.mem (M.ordered i (M.app u i)) U) ∧
    ∃ h, M.Map h M.omega U ∧ NativeRule6Tuple M S u k β h ∧ NodeAt M k s b h := by
  have hit := run.every kw sm ss bm bt um uf
  have uu := (fields tr (tr _ su _ hit)).2
  have pair i (hi : M.mem i k) := tr _ uu _ (um.2 _ hi).2
  obtain ⟨h,hm,tu,_⟩ := native_rule6_assignment_with_padding kw um (fun _ h => h) su pair bu su
  exact ⟨uu,pair,h,hm,tu,(node_iff um hm tu).mpr hit⟩
end Current
end Arena
end IU13B1.Neeman
