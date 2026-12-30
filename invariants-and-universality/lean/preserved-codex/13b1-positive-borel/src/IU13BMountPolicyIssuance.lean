import IU13BMountPolicyBankOffer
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

variable {Lang Sat mark Codes : M.obj}

theorem Ground.of_issued (jw : M.mem j M.omega) (kw : M.mem k M.omega) (tm : M.Map t k M.omega)
    (lm : M.Map Lang q.atoms.types (M.power Codes)) (pm : M.Map q.payload q.atoms.types (M.power Codes))
    (cof : ∀ b, M.mem b δ → ∃ d u, M.mem d δ ∧ M.mem b d ∧ Issued q Lang Sat g a w mark d u) :
    ∃ R, Rich M δ W R ∧ ∀ d y, M.atPair R d y → ∃ u, y = IITriple M j t u ∧
      Issued q Lang Sat g a w mark d u := by
  obtain ⟨R,r⟩ := q.offer_table j t a w Lang Sat g mark
  refine ⟨R,?_,?_⟩
  · intro b bd
    obtain ⟨d,u,dd,lt,ut,dom,ar,el,ex,mem,truth⟩ := cof _ bd
    have stock := (q.scheme.mount.moves _).mpr ⟨j,k,t,u,rfl,jw,kw,tm,ut⟩
    have ym := q.allowed.bounded _ stock
    exact ⟨d,_,dd,lt,ym,(r.2 _ _ dd ym).mpr
      ⟨u,_,_,_,rfl,rfl,ut,dom,ar,el,ex,(lm.2 _ ut).2,(pm.2 _ ut).2,mem,truth⟩⟩
  intro d y dy
  obtain ⟨_,_,dd,ym,e⟩ := r.1 _ dy
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  obtain ⟨u,_,C,B,rfl,eq,ut,dom,ar,el,ex,lc,pb,cm,tr⟩ := (r.2 _ _ dd ym).mp dy
  obtain rfl := map_at lm lc
  obtain rfl := map_at pm pb
  exact ⟨u,eq,ut,dom,ar,el,ex,cm,tr⟩

end Policies
end Arena
end IU13B1.Neeman
