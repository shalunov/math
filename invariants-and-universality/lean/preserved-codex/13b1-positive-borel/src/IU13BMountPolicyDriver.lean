import IU13BMountPolicyStable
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

def Datum (M : ZFCModel.{0}) (ii typ h z : M.obj) :=
  ∃ y k, M.atPair ii h y ∧ k = M.ordered h y ∧ M.atPair typ k z

def post (M : ZFCModel.{0}) (ii typ h : M.obj) :=
  M.app typ (M.ordered h (M.app ii h))

variable (m₀ : Stable M Clock H N L Y I Z O raw A typ act start)
include m₀
variable (im : M.Map ii H Y) (legal : ∀ h, M.mem h H → M.atPair A h (M.app ii h))
include im

theorem Stable.atPost (hh : M.mem h H) :
    M.mem (post M ii typ h) Z ∧ Datum M ii typ h (post M ii typ h) ∧
      ∀ z, Datum M ii typ h z → post M ii typ h = z := by
  obtain ⟨ym,e⟩ := im.2 _ hh
  have key := (m₀.keys _).mpr ⟨_,_,hh,ym,rfl⟩
  refine ⟨(m₀.posts.2 _ key).1,⟨_,_,e,rfl,(m₀.posts.2 _ key).2⟩,?_⟩
  rintro z ⟨y,_,hy,rfl,p⟩
  unfold post
  rw [map_at im hy]
  exact map_at m₀.posts p

theorem Stable.driver (r : M.obj) :
    ∃ d, M.Map d N M.two ∧ ∀ h, M.mem h N →
      (Half M Clock (M.app L h) → M.app d h = M.app act (post M ii typ h)) ∧
      ∀ i, M.mem i M.omega → M.app L h = M.succ (M.app Clock i) →
        (M.app d h = M.one ↔ M.mem i r) := by
  obtain ⟨p,pm,read⟩ := Current.interleave m₀.clock M.empty r
  obtain ⟨D,u⟩ := M.relate N M.two
    (push L (push Clock (push ii (push typ (push act (M.env p))))))
    (fun a => ∃ n z, M.atPair (a 2) (a 0) n ∧ Datum M (a 4) (a 5) (a 0) z ∧
      (Half M (a 3) n → M.atPair (a 6) z (a 1)) ∧ (¬ Half M (a 3) n → M.atPair (a 7) n (a 1)))
    (by unfold Datum Half; sets16410)
  obtain ⟨d,m,use⟩ := select u fun h hn => by
    have hh := m₀.inside _ hn
    obtain ⟨nw,ln⟩ := m₀.len.2 _ hh
    obtain ⟨zz,datum,_⟩ := m₀.atPost im hh
    by_cases e : Half M Clock (M.app L h)
    · have act' := m₀.actions.2 _ zz
      exact ⟨_,act'.1,_,_,ln,datum,fun _ => act'.2,fun u => (u e).elim⟩
    have c := pm.2 _ nw
    exact ⟨_,c.1,_,_,ln,datum,fun u => (e u).elim,fun _ => c.2⟩
  refine ⟨d,m,?_⟩
  intro h hn
  obtain ⟨n,z,ln,t,yes,no⟩ := use _ hn
  obtain rfl := map_at m₀.len ln
  obtain rfl := (m₀.atPost im (m₀.inside _ hn)).2.2 _ t
  refine ⟨fun e => (map_at m₀.actions (yes e)).symm,?_⟩
  intro i iw li
  have odd : ¬Half M Clock (M.app L h) := li.symm ▸ (on_clock m₀.clock iw).2
  have e : M.app p (M.app L h) = M.app d h := map_at pm (no odd)
  rw [←e,li]
  exact (read i iw).2

end Policies
end Arena
end IU13B1.Neeman
