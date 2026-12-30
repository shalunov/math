import IU13BNativeRule5MountBook
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 11000000
open IU16410 IU16410.ZFCModel IU13B2.Dyadic.InternalTree.Loom

namespace IU13B1.NativeGstar
variable {M : ZFCModel.{0}}

def HistoryNiceAdvance (M : ZFCModel.{0}) (L ii typ raw x h h' : M.obj) : Prop :=
  ∃ n y j z b w, M.atPair L h n ∧ M.atPair ii h y ∧
    j = M.ordered h y ∧ M.atPair typ j z ∧ M.atPair x n b ∧
    w = M.ordered z b ∧ M.atPair raw w h'

def OutputHistory (M : ZFCModel.{0}) (H X L ii typ raw root x b G : M.obj) : Prop :=
  M.Map b M.omega X ∧ M.Map G M.omega H ∧ M.app G M.empty = root ∧
    ∀ n, M.mem n M.omega →
      (M.app b n = M.empty ↔ ¬ M.mem n x) ∧
      (M.app b n = M.succ M.empty ↔ M.mem n x) ∧ M.app L (M.app G n) = n ∧
      HistoryNiceAdvance M L ii typ raw b (M.app G n) (M.app G (M.succ n))

theorem exact_history_selected_append {H Y Z X A J K L ii typ raw word append x h h' : M.obj}
    (lm : M.Map L H M.omega) (im : M.Map ii H Y) (tm : M.Map typ J Z)
    (jp : M.Product H Y J) (xm : M.Map x M.omega X) (rm : M.Map raw K H)
    (shape : ∀ h y, M.mem h H → M.mem y Y → ∃ r : GStarRound M,
      M.app typ (M.ordered h y) = M.ordered h (packet r) ∧
      y = IITriple M r.l r.t r.u ∧ ∀ b, M.mem b X → M.mem (packet (withRaw r b)) A)
    (rawRead : ∀ h (r : GStarRound M) b, M.mem h H → M.mem (M.ordered h (packet r)) Z →
      M.mem b X → M.mem (packet (withRaw r b)) A →
      M.app raw (M.ordered (M.ordered h (packet r)) b) =
        M.app append (M.ordered h (packet (withRaw r b))))
    (appendRead : ∀ h a, M.mem h H → M.mem a A →
      let q := M.app append (M.ordered h a)
      M.app L q = M.succ (M.app L h) ∧
      M.sub (M.app word h) (M.app word q) ∧ M.app (M.app word q) (M.app L h) = a)
    (hh : M.mem h H) (edge : HistoryNiceAdvance M L ii typ raw x h h') :
    M.app L h' = M.succ (M.app L h) ∧ M.sub (M.app word h) (M.app word h') ∧
    ∃ r : GStarRound M, M.app (M.app word h') (M.app L h) = packet r ∧
      r.x = M.app x (M.app L h) ∧ M.app ii h = IITriple M r.l r.t r.u := by
  obtain ⟨n,y,j,z,b,w,ln,iy,rfl,tz,xb,rfl,ar⟩ := edge
  have yw := (pair_domain im iy).2
  have jh := (jp _).mpr ⟨h,y,hh,yw,rfl⟩
  obtain ⟨r,zr,yr,good⟩ := shape _ _ hh yw
  have ze := (map_at tm tz).symm.trans zr
  have stockZ : M.mem (M.ordered h (packet r)) Z := by
    rw [←zr]
    exact (tm.2 _ jh).1
  have bw := (pair_domain xm xb).2
  have replace := rawRead _ _ _ hh stockZ bw (good _ bw)
  have endEq : h' = M.app append (M.ordered h (packet (withRaw r b))) :=
    (map_at rm ar).symm.trans ((congrArg (fun v => M.app raw (M.ordered v b)) ze).trans replace)
  have a := appendRead _ _ hh (good _ bw)
  change M.app L (M.app append (M.ordered h (packet (withRaw r b)))) = M.succ (M.app L h) ∧
    M.sub (M.app word h) (M.app word (M.app append (M.ordered h (packet (withRaw r b))))) ∧
    M.app (M.app word (M.app append (M.ordered h (packet (withRaw r b))))) (M.app L h) =
      packet (withRaw r b) at a
  rw [endEq]
  exact ⟨a.1,a.2.1,withRaw r b,a.2.2,
    ((map_at xm xb).symm.trans (congrArg (M.app x) (map_at lm ln).symm)),
    (map_at im iy).trans yr⟩

end IU13B1.NativeGstar
