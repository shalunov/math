import IU13BMountPolicyPrior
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

variable {𝓔 : ZFCModel.{0}} {ι : Inclusion M 𝓔}
variable (q : Ground M δ W Clock)

variable {enumE indexE leadE histE playE moveE labE : 𝓔.obj}
variable (ex : Expansion ι q enumE moveE indexE leadE) (t₀ : Track ι q moveE histE playE)
include ex t₀

theorem Ground.fits (pr : Previous ι q histE moveE j k t u w) : M.sub k j := by
  obtain ⟨jw,_,tm,⟨l,ey⟩,_⟩ := pr
  obtain ⟨h,y,_,_,_,he,ln,move,ye,_⟩ := q.round ex t₀ jw
  rw [he] at ye
  have eq := ι.inj _ _ (ye.trans ey.symm)
  rw [eq] at move
  obtain ⟨hh,ym,_⟩ := q.scheme.key move
  obtain ⟨r,_,rn,e,_,_,rm,_,_,_,_,_,fits,_⟩ := (q.scheme.mount.rows _ hh _ ym).mp move
  obtain ⟨_,p⟩ := ordered_inj (M := M) e
  obtain ⟨t₁,_⟩ := ordered_inj (M := M) p
  rw [t₁] at tm
  rw [←ln,←rn]
  exact fun i ik => (fits _ (pair_domain rm (tm.2 _ ik).2).1).1

theorem Ground.visible (nw : M.mem n M.omega)
    (hn : M.mem h q.positions) (eh : ι.j h = 𝓔.app histE (ι.j n))
    (ln : M.app q.book.Length h = n) (sm : M.Map s k M.two)
    (sp : 𝓔.sub (ι.j s) playE) (fit : M.sub k n) :
    ∀ i, M.mem i k → M.mem i n ∧ M.app s i = M.app (M.app q.book.Inputs h) i := by
  obtain ⟨xm,xp⟩ := q.raw_prefix ex t₀ nw hn eh ln
  intro i ik
  refine ⟨fit _ ik,ι.inj _ _ ?_⟩
  exact (map_at t₀.2.1 (sp _ ((ι.graph _ _ _).mpr (sm.2 _ ik).2))).symm.trans
    (map_at t₀.2.1 (xp _ ((ι.graph _ _ _).mpr (xm.2 _ (fit _ ik)).2)))

end Policies
end Arena
end IU13B1.Neeman
