import IU11121RowsLimitTree
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}

theorem copy_weight (tr : Truncation V κ N p T f b l) (U : V.obj) :
    ∃ a, V.Map a U V.omega ∧ (∀ v, V.mem v U → V.sub (V.app a v) b) ∧
      ∀ v, V.mem v U → V.mem v T → V.app a v = V.app f v := by
  obtain ⟨R,rr⟩ := V.relate U V.omega (push f (V.env b))
    (fun z => V.sub (z 1) (z 3) ∧ ∀ y, V.atPair (z 2) (z 0) y → z 1 = y) (by sets16410)
  obtain ⟨a,ma,ev⟩ := select rr (by
    intro v _
    by_cases mv : V.mem v T
    · exact ⟨_,(tr.1.2 _ mv).1,tr.2.2.2.1 _ mv,fun _ h => map_at tr.1 h⟩
    exact ⟨V.empty,V.laws.infinity.1.1,fun _ h => (V.laws.empty_spec _ h).elim,
      fun _ h => (mv (pair_domain tr.1 h).1).elim⟩)
  exact ⟨a,ma,fun _ m => (ev _ m).1,fun v m h => (ev _ m).2 _ (tr.1.2 v h).2⟩

theorem match_local (mp : V.Map p T A) (mq : V.Map q U B)
    (eq : MatchBelow V κ N p q l) (mk : V.mem (V.succ k) l)
    (mu : V.mem s U) (mt : V.mem s T)
    (old : LocalBound V.toSets κ N T f s k g)
    (ev : ∀ v, V.mem v U → V.mem v T → V.app a v = V.app f v) :
    LocalBound V.toSets κ N U a s k g := by
  intro h ck
  obtain ⟨D,S,rd,ct,P,pr,le⟩ := old h ck
  refine ⟨D,S,rd,?_,P,?_,le⟩
  · intro z
    rw [ct]
    constructor
    · rintro ⟨v,i,ch,sub,mi,rfl⟩
      have cu := (match_child mp mq eq mk).mp ch
      exact ⟨v,i,cu,sub,(ev _ cu.1 ch.1).symm ▸ mi,rfl⟩
    rintro ⟨v,i,ch,sub,mi,rfl⟩
    have cv := (match_child mp mq eq mk).mpr ch
    exact ⟨v,i,cv,sub,(ev _ ch.1 cv.1) ▸ mi,rfl⟩
  rw [ev s mu mt]
  exact pr

theorem match_attains (old : InternalTree.Tree V.toSets κ Φ N p T r)
    (new : InternalTree.Tree V.toSets κ Φ N q U r)
    (eq : MatchBelow V κ N p q l) (dom : V.sub (V.succ α.val) l)
    (h : Attains V κ N p T r a b α.val) :
    Attains V κ N q U r a b α.val := by
  obtain ⟨f,w,x,y,tr,mx,my,xy⟩ := h
  obtain ⟨u,mu,bd,ev⟩ := copy_weight tr U
  obtain ⟨_,mp⟩ := old.1
  obtain ⟨_,mq⟩ := new.1
  refine ⟨u,w,x,y,⟨mu,tr.2.1,tr.2.2.1,bd,?_⟩,mx,?_,xy⟩
  · intro s k n g P ms cell mk
    have nd := (cell_data new ms cell).1
    have ml := dom _ ((V.mem_succ _ _).mpr (.inl mk))
    have mt := (match_domain mp mq eq nd ml).mpr ms
    have cp : InternalTree.Cell V.toSets p s k n g P := (match_value mp mq eq nd ml ms).trans cell
    have lt : (show Iℕ V from ⟨k,nd.1⟩) < α := ProductSpace.N.lt.mpr mk
    have step := (step_le.mpr lt).trans_lt (plus_incr α ProductSpace.N.one_pos)
    have z := ProductSpace.N.lt.mp step
    rw [next_val,next_val] at z
    exact match_local mp mq eq (dom _ z) ms mt (tr.2.2.2.2 _ _ _ _ _ mt cp mk) ev
  rw [ev r new.2.1 old.2.1]
  exact my

end
end IU11121.Spectra.FreshRows
