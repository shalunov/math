import IU13BMountCurrentBitRead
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

/-- Recover the domain of the witness map from the ordinal component of the
product, retaining the smaller codomain read from the actual full branch. -/
theorem node_map (tree : OrdinalGameTree M F d κ C) (packed : PackedGameTree M π C T)
    (node : M.mem (PackNode M n l r z a x g) T) (gm : M.Map f M.omega δ) (gf : M.sub g f) :
    M.Map g n δ := by
  obtain ⟨_,_,U,_,_,_,rank,_,product⟩ := tree
  obtain ⟨n',_,_,_,_,p',g',eq,_,_,_,_,_,h⟩ := (packed _).mp node
  have eq₁ := (ordered_inj (M := M) (ordered_inj (M := M) eq).1).1
  obtain ⟨m,_,_,_,eq₂,hu,_⟩ := (product _).mp h
  have le := (ordered_inj (M := M) eq₂).1
  rw [←le,←eq₁] at hu
  have mg := ((rankedTree_at rank).mp hu).2.2.2.1
  exact ⟨mg.1,fun _ hi => ⟨(pair_domain gm (gf _ (mg.2 _ hi).2)).2,(mg.2 _ hi).2⟩⟩

def Through (V : ZFCModel.{0}) (Γ S raw t f : V.obj) :=
  V.Map raw V.omega V.two ∧ V.Map t V.omega V.omega ∧ V.Map f V.omega Γ ∧
    ∀ k, V.mem k V.omega → ∃ s b u, V.Map s k V.two ∧ V.sub s raw ∧
      V.Map b k V.omega ∧ V.sub b t ∧ V.Map u k Γ ∧ V.sub u f ∧
      V.mem (V.ordered (V.ordered s b) u) S

theorem Through.every {s' t' f' : M.obj} (b : Through M Γ S p t f)
    (kw : M.mem k M.omega) (sm : M.Map s' k M.two) (ss : M.sub s' p)
    (tm : M.Map t' k M.omega) (tt : M.sub t' t)
    (fm : M.Map f' k Γ) (ff : M.sub f' f) :
    M.mem (M.ordered (M.ordered s' t') f') S := by
  obtain ⟨s,u,v,d,e,g,h,i,j,node⟩ := b.2.2.2 k kw
  have eq {x A z y : M.obj} (m : M.Map x M.omega A) (a : M.Map z k A) (b : M.Map y k A)
      (c : M.sub z x) (d : M.sub y x) : z = y :=
    M.map_ext a b fun _ h => (map_at m (c _ (a.2 _ h).2)).symm.trans
      (map_at m (d _ (b.2 _ h).2))
  rwa [eq b.1 sm d ss e,eq b.2.1 tm g tt h,eq b.2.2.1 fm i ff j]
end Current
end Arena
end IU13B1.Neeman
