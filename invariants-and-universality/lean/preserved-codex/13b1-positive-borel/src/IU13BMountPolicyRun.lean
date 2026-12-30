import IU13BMountPolicyDriver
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

def Trace (M : ZFCModel.{0}) (ω zero two Clock N L ii typ raw act start G p : M.obj) :=
  M.Map G ω N ∧ M.Map p ω two ∧ M.atPair G zero start ∧
    ∀ n h, M.atPair G n h → M.atPair L h n ∧
      ∃ z x y k m, Datum M ii typ h z ∧ M.atPair p n x ∧ k = M.ordered z x ∧
        M.atPair raw k y ∧ m = M.succ n ∧ M.atPair G m y ∧
        (Half M Clock n → M.atPair act z x)

def Reads (M : ZFCModel.{0}) (Clock one p l r : M.obj) :=
  ∀ i j, M.atPair Clock i j →
    (M.atPair p j one ↔ M.mem i l) ∧
      ∃ k, k = M.succ j ∧ (M.atPair p k one ↔ M.mem i r)

theorem reads_iff (c : GStarBinaryClock M Clock) (pm : M.Map p M.omega M.two) :
    Reads M Clock M.one p l r ↔ Current.Read M Clock p l r := by
  constructor
  · intro a
    refine ⟨pm,?_⟩
    intro i iw
    obtain ⟨jw,ij⟩ := c.1.2 _ iw
    obtain ⟨e,_,rfl,f⟩ := a _ _ ij
    exact ⟨(Current.one_at pm jw).symm.trans e,
      (Current.one_at pm (M.laws.infinity.1.2 _ jw)).symm.trans f⟩
  intro a i j ij
  have iw := (pair_domain c.1 ij).1
  have jw := (c.1.2 _ iw).1
  rw [←map_at c.1 ij]
  exact ⟨(Current.one_at pm jw).trans (a.2 _ iw).1,_ ,rfl,
    (Current.one_at pm (M.laws.infinity.1.2 _ jw)).trans (a.2 _ iw).2⟩
variable (m₀ : Stable M Clock H N L Y I Z O raw A typ act start)
include m₀
variable (im : M.Map ii H Y) (legal : ∀ h, M.mem h H → M.atPair A h (M.app ii h))
include im

include legal

theorem Stable.step (r : M.obj) :
    ∃ d a, M.Map d N M.two ∧ M.Map a N N ∧
    ∀ h, M.mem h N →
      (Half M Clock (M.app L h) → M.app d h = M.app act (post M ii typ h)) ∧
      (∀ i, M.mem i M.omega → M.app L h = M.succ (M.app Clock i) →
        (M.app d h = M.one ↔ M.mem i r)) ∧
      M.atPair raw (M.ordered (post M ii typ h) (M.app d h)) (M.app a h) ∧
      M.app L (M.app a h) = M.succ (M.app L h) := by
  obtain ⟨d,m,read⟩ := m₀.driver im r
  obtain ⟨U,u⟩ := M.relate N N (push ii (push typ (push d (M.env raw))))
    (fun s => ∃ z x k, Datum M (s 2) (s 3) (s 0) z ∧ M.atPair (s 4) (s 0) x ∧
      k = M.ordered z x ∧ M.atPair (s 5) k (s 1)) (by unfold Datum; sets16410)
  have next (h) (hn : M.mem h N) := m₀.next h _ hn (im.2 _ (m₀.inside _ hn)).1
    (legal _ (m₀.inside _ hn)) _ (m.2 _ hn).1 (read _ hn).1
  obtain ⟨a,m',t⟩ := select u fun h hn => by
    obtain ⟨z,e,_⟩ := m₀.atPost im (m₀.inside _ hn)
    have pair := (m₀.inputs _).mpr ⟨_,_,z,(m.2 _ hn).1,rfl⟩
    exact ⟨_,(next _ hn).1,_,_,_,e,(m.2 _ hn).2,rfl,(m₀.advance.2 _ pair).2⟩
  refine ⟨d,a,m,m',?_⟩
  intro h hn
  obtain ⟨z,x,k,zp,xp,rfl,v⟩ := t _ hn
  obtain rfl := (m₀.atPost im (m₀.inside _ hn)).2.2 _ zp
  obtain rfl := map_at m xp
  have e : M.atPair raw (M.ordered (post M ii typ h) (M.app d h)) (M.app a h) := v
  refine ⟨(read _ hn).1,(read _ hn).2,e,?_⟩
  rw [←map_at m₀.advance e]
  exact (next _ hn).2

end Policies
end Arena
end IU13B1.Neeman
