import IU13BMountCurrentLetters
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

theorem decode (abc : Alphabet M δ Γ) (fm : M.Map f M.omega Γ) :
    ∃ z a x g, real M z ∧ real M a ∧ real M x ∧ M.Map g M.omega δ ∧ Spells M Γ f z a x g := by
  obtain ⟨z,zh⟩ := M.cut M.omega (push f (M.env M.one))
    (fun s => ∃ w b c e β, M.atPair (s 1) (s 0) w ∧ Letter M w b c e β ∧ b = s 2)
    (by unfold Letter; sets16410)
  obtain ⟨a,ah⟩ := M.cut M.omega (push f (M.env M.one))
    (fun s => ∃ w b c e β, M.atPair (s 1) (s 0) w ∧ Letter M w b c e β ∧ c = s 2)
    (by unfold Letter; sets16410)
  obtain ⟨x,xh⟩ := M.cut M.omega (push f (M.env M.one))
    (fun s => ∃ w b c e β, M.atPair (s 1) (s 0) w ∧ Letter M w b c e β ∧ e = s 2)
    (by unfold Letter; sets16410)
  obtain ⟨R,r⟩ := M.relate M.omega δ (M.env f)
    (fun s => ∃ w b c e, M.atPair (s 2) (s 0) w ∧ Letter M w b c e (s 1))
    (by unfold Letter; sets16410)
  change M.Rel M.omega δ R (fun i β => ∃ w b c e, M.atPair f i w ∧ Letter M w b c e β) at r
  obtain ⟨g,gm,gr⟩ := select r (by
    intro i iw
    obtain ⟨b,c,e,β,_,_,_,bd,eq⟩ := (abc _).mp (fm.2 _ iw).1
    exact ⟨β,bd,_,b,c,e,(fm.2 _ iw).2,letter_iff.mpr eq⟩)
  refine ⟨z,a,x,g,(M.laws.power_spec _ _).mpr (fun _ a => ((zh _).mp a).1),
    (M.laws.power_spec _ _).mpr (fun _ a => ((ah _).mp a).1),
    (M.laws.power_spec _ _).mpr (fun _ a => ((xh _).mp a).1),gm,fm,?_⟩
  intro i iw
  obtain ⟨t,b,c,e,ft,w⟩ := gr i iw
  rw [← map_at fm ft] at w
  refine ⟨b,c,e,_,w,?_,?_,?_,(gm.2 _ iw).2⟩
  · constructor
    · exact fun u => (zh _).mpr ⟨iw,_,_,_,_,_,(fm.2 _ iw).2,w,u⟩
    · intro a
      obtain ⟨_,_,_,_,_,_,fw,r,u⟩ := (zh _).mp a
      rw [← map_at fm fw] at r
      exact (w.unique r).1.trans u
  · constructor
    · exact fun u => (ah _).mpr ⟨iw,_,_,_,_,_,(fm.2 _ iw).2,w,u⟩
    · intro a
      obtain ⟨_,_,_,_,_,_,fw,r,u⟩ := (ah _).mp a
      rw [← map_at fm fw] at r
      exact (w.unique r).2.1.trans u
  · constructor
    · exact fun u => (xh _).mpr ⟨iw,_,_,_,_,_,(fm.2 _ iw).2,w,u⟩
    · intro a
      obtain ⟨_,_,_,_,_,_,fw,r,u⟩ := (xh _).mp a
      rw [← map_at fm fw] at r
      exact (w.unique r).2.2.1.trans u
end Current
end Arena
end IU13B1.Neeman
