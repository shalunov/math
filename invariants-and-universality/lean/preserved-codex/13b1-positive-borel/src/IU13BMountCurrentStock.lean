import IU13BMountCurrentWindow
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

open Rule5 Rule5.HistoryMark

theorem stock (M : ZFCModel.{0}) (Clock T δ Γ : M.obj) : ∃ S, Tree M Clock T δ Γ S := by
  obtain ⟨B,b⟩ := history_finite_words M M.two
  obtain ⟨N,n⟩ := history_finite_words M M.omega
  obtain ⟨L,l⟩ := history_finite_words M Γ
  obtain ⟨P,p⟩ := M.cartesian B N
  obtain ⟨Q,q⟩ := M.cartesian P L
  obtain ⟨S,r⟩ := M.cut Q (push M.omega (push M.two (push Γ (push Clock
    (push M.one (push T (M.env δ)))))))
    (fun h => ∃ k s t f a, h 0 = M.ordered a f ∧ a = M.ordered s t ∧ M.mem k (h 1) ∧
      M.Map s k (h 2) ∧ M.Map t k (h 1) ∧ M.Map f k (h 3) ∧
      Windows M (h 4) (h 5) (h 1) (h 6) (h 7) k s f)
    (by unfold Windows Slice Visible Digit Letter packedFields; sets16410)
  refine ⟨S,fun v => (r _).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,k,s,t,f,a,rfl,rfl,t₀⟩
    exact ⟨k,s,t,f,rfl,t₀⟩
  rintro ⟨k,s,t,f,rfl,kw,sm,tm,fm,w⟩
  exact ⟨(q _).mpr ⟨_,_,(p _).mpr ⟨_,_,(b _).mpr ⟨_,kw,sm⟩,(n _).mpr ⟨_,kw,tm⟩,rfl⟩,
    (l _).mpr ⟨_,kw,fm⟩,rfl⟩,k,s,t,f,_,rfl,rfl,kw,sm,tm,fm,w⟩
end Current
end Arena
end IU13B1.Neeman
