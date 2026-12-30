import IU13BMountWidthLaterPlane
import IU13BMountDeriveCover
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
open IU16410.ZFCModel.Bank13B2 IU13B1.RankClock
namespace Derived
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T G J μ p q x y a z N R π α e θ β f h b c δ W' : M.obj}
set_option maxHeartbeats 20000000
open RankSets

variable (kit : LocalKit M N X Y j κ ρ I J D A E F H)
variable (m : Plane M X κ ρ E F H T R P G)

include kit m in
theorem LocalKit.evaluate (u : Entry M X κ ρ E f a) :
    M.mem (M.app (M.app j f) a) Y ∧ M.atPair (M.app j f) a (M.app (M.app j f) a) ∧
    ∀ v, M.atPair (M.app j f) a v → M.app (M.app j f) a = v := by
  obtain ⟨fx,ar,Q,B,part,key,h⟩ := u
  obtain ⟨qx,read⟩ := kit.unary.edge key
  have aq := (read a ar).mp h
  obtain ⟨C,cx,fc,tr⟩ := m.bounds _ fx
  have fm := part.2.map
  have graph : M.Map f Q C := ⟨fm.1,fun _ i => ⟨edge_mem tr fc (fm.2 _ i).2,(fm.2 _ i).2⟩⟩
  have image := elementary_literal_map_image kit.elem kit.source.toFiniteCore.trans kit.trans qx cx fx graph
  exact ⟨kit.trans _ (kit.elem.1.2 _ cx).1 _ (image.2 _ aq).1,(image.2 _ aq).2,
    fun _ hit => map_at image hit⟩

include kit m in
theorem LocalKit.comparison (u : Entry M X κ ρ E f a) (v : Entry M X κ ρ E g b) (bit : Bool) :
    testAt M bit (ev M G f a) (ev M G g b) ↔
    testAt M bit (M.app (M.app j f) a) (M.app (M.app j g) b) := by
  obtain ⟨_,_,Q,_,uf,_,_⟩ := id u
  obtain ⟨_,_,W,_,vg,_,_⟩ := id v
  obtain ⟨S,_,test⟩ := actual_short_binary_test kit.sq uf vg bit
  obtain ⟨C,row⟩ := m.dom _ _ Q W u.1 v.1 uf vg _ _ test
  have lift := m.loc.up kit.elem kit.trans
  have shifted := elementary_copies_binary_test kit.elem kit.source.toFiniteCore.trans kit.trans u.1 v.1
    (kit.pair.edge row).1 (fun _ _ => kit.source.toFiniteCore.ordered) (fun _ _ => lift.ordered) test
  have e := (m.rect.exact test row).trans (kit.pair.pair kit.sq' row u.2.1 v.2.1)
  have left : testAt M bit (ev M G f a) (ev M G g b) ↔ M.atPair (M.app j S) a b := by
    cases bit
    · exact (m.edge _ _ (u.stock m.terms) (v.stock m.terms)).trans e
    exact (m.eq _ _ (u.stock m.terms) (v.stock m.terms)).trans e
  obtain ⟨_,ra,ea⟩ := kit.evaluate m u
  obtain ⟨_,rb,eb⟩ := kit.evaluate m v
  rw [left]
  constructor
  · intro ab
    obtain ⟨_,_,x,y,fx,gy,h,t⟩ := (shifted _).mp ab
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) h
    rw [ea _ fx,eb _ gy]
    exact t
  intro ab
  exact (shifted _).mpr ⟨_,_,_,_,ra,rb,rfl,ab⟩


end Derived
end IU13B1.Neeman
