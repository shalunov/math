import IU13BMountShiftTest
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

open RankSets
variable {θ β f h b c A' R' W' N' p' q' : M.obj}

theorem Rectangles.exact {bit : Bool} (h : Rectangles M Z κ E F)
    (test : ShortBinaryTest M f g S bit) (row : M.atPair F S C) :
    ShortExtenderRead M F (M.ordered f a) (M.ordered g b) bit ↔ M.atPair C a b := by
  constructor
  · rintro ⟨_,_,_,_,S',_,e,v,t',u',p⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) v
    have same : S' = S := M.laws.ext _ _ (fun i => (t' _).trans (test _).symm)
    subst S'
    exact h.single _ _ _ u' row ▸ p
  exact fun p => ⟨_,_,_,_,_,_,rfl,rfl,test,row,p⟩

namespace Transfer
variable (d : Transfer M Y X Z Q π σ κ ρ E F θ J L)
variable (o : Plane M Z κ ρ E F H T₀ R₀ N G₀)
variable (m : Lifted M Q σ κ ρ E F H l r T R P G)
include d o m

theorem atomic (u : Entry M Z κ ρ E f a) (v : Entry M Z κ ρ E g b) (bit : Bool) :
    testAt M bit (ev M G₀ f a) (ev M G₀ g b) ↔
      testAt M bit (ev M G (M.app π f) (M.app σ a)) (ev M G (M.app π g) (M.app σ b)) := by
  obtain ⟨_,_,D,_,uf,_,_⟩ := id u
  obtain ⟨_,_,W,_,vg,_,_⟩ := id v
  obtain ⟨_,k⟩ := M.cartesian κ κ
  obtain ⟨S,_,test⟩ := actual_short_binary_test k uf vg bit
  obtain ⟨C,row⟩ := o.dom _ _ D W u.1 v.1 uf vg _ _ test
  obtain ⟨t',r',q⟩ := d.lift_test u v test row
  have h := ((o.rect.exact test row).trans q.symm).trans (m.rect.exact t' r').symm
  have eq := m.exactRead _ _ ((d.key u).stock m.terms) ((d.key v).stock m.terms)
  cases bit
  · exact ((o.edge _ _ (u.stock o.terms) (v.stock o.terms)).trans h).trans eq.2.symm
  exact ((o.eq _ _ (u.stock o.terms) (v.stock o.terms)).trans h).trans eq.1.symm
end Transfer
end IU13B1.Neeman
