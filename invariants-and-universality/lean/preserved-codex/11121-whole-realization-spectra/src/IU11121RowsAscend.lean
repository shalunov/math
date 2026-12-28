import IU11121RowsJointExclusion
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


def Ascend (V : ZFCModel.{0}) (w f t : V.obj) :=
  (∀ i x, V.atPair t i x → V.mem w x ∧ ∀ j, V.mem j i → ∃ y, V.atPair t j y) ∧
  ∀ i j x y, V.atPair t i x → V.atPair t j y → (i = j → x = y) ∧
    (V.mem i j → V.mem x y ∧ ∀ z, V.atPair f x z → V.mem z y)

theorem ascend_max (V : ZFCModel.{0}) (p w f : V.obj) :
    ∃ t, V.sub t p ∧ Ascend V w f t ∧
      ∀ u, V.sub u p → Ascend V w f u → V.sub t u → u = t := by
  obtain ⟨B,hB⟩ := V.cut (V.power p) (push w (V.env f))
    (fun a => Ascend V (a 1) (a 2) (a 0)) (by unfold Ascend; sets16410)
  have mem (t) : V.mem t B ↔ V.sub t p ∧ Ascend V w f t :=
    (hB t).trans (and_congr (V.laws.power_spec _ _) Iff.rfl)
  have sub (x) (m : V.mem x B) := ((mem x).mp m).1
  have ok (x) (m : V.mem x B) := ((mem x).mp m).2
  have em : V.mem V.empty B := (mem _).mpr ⟨fun _ m => (V.laws.empty_spec _ m).elim,
    fun _ _ m => (V.laws.empty_spec _ m).elim,fun _ _ _ _ m => (V.laws.empty_spec _ m).elim⟩
  obtain ⟨t,mt,top⟩ := maximal em (fun _ _ _ m => (V.laws.empty_spec _ m).elim) (by
    intro c cb line _
    have inc (s) (ms : V.mem s c) : V.sub s (V.sUnion c) :=
      fun _ m => (sup_rule V _ _).mpr ⟨s,ms,m⟩
    apply (mem _).mpr
    refine ⟨?_,?_,?_⟩
    · intro z mz
      obtain ⟨s,ms,sz⟩ := (sup_rule V _ _).mp mz
      exact sub _ (cb _ ms) _ sz
    · intro i x e
      obtain ⟨s,ms,sz⟩ := (sup_rule V _ _).mp e
      obtain ⟨hi,d⟩ := (ok _ (cb _ ms)).1 _ _ sz
      refine ⟨hi,?_⟩
      intro j mj
      obtain ⟨y,ey⟩ := d _ mj
      exact ⟨y,inc _ ms _ ey⟩
    intro i j x y e h
    obtain ⟨s,ms,sz⟩ := (sup_rule V _ _).mp e
    obtain ⟨q,mq,qz⟩ := (sup_rule V _ _).mp h
    rcases line _ _ ms mq with l|l
    · exact (ok _ (cb _ mq)).2 _ _ _ _ (l _ sz) qz
    exact (ok _ (cb _ ms)).2 _ _ _ _ sz (l _ qz))
  exact ⟨t,sub _ mt,ok _ mt,fun u up hu => top u ((mem _).mpr ⟨up,hu⟩)⟩

theorem ascend_add (ok : Ascend V w f t) (absent : ∀ x, ¬ V.atPair t i x)
    (below : ∀ j, V.mem j i → ∃ y, V.atPair t j y) (wx : V.mem w x)
    (high : ∀ j y, V.atPair t j y → V.mem y x ∧ ∀ z, V.atPair f y z → V.mem z x) :
    Ascend V w f (V.adjoin t (V.ordered i x)) := by
  have read (j y) : V.atPair (V.adjoin t (V.ordered i x)) j y ↔ V.atPair t j y ∨ j = i ∧ y = x :=
    (V.adjoin_iff _ _ _).trans (or_congr Iff.rfl
      ⟨ordered_inj (M := V),fun ⟨a,b⟩ => by rw [a,b]⟩)
  have inc (j) (ex : ∃ y, V.atPair t j y) : ∃ y, V.atPair (V.adjoin t (V.ordered i x)) j y :=
    ex.imp (fun _ e => (read _ _).mpr (.inl e))
  constructor
  · intro j y h
    rcases (read _ _).mp h with g|⟨rfl,rfl⟩
    · exact ⟨(ok.1 _ _ g).1,fun _ m => inc _ ((ok.1 _ _ g).2 _ m)⟩
    exact ⟨wx,fun _ m => inc _ (below _ m)⟩
  intro j k y z h e
  rcases (read _ _).mp h with g|⟨rfl,rfl⟩ <;> rcases (read _ _).mp e with l|⟨a,b⟩
  · exact ok.2 _ _ _ _ g l
  · subst k z
    exact ⟨fun e => (absent _ (e ▸ g)).elim,fun _ => high _ _ g⟩
  · refine ⟨fun e => (absent _ (e.symm ▸ l)).elim,?_⟩
    intro m
    obtain ⟨_,u⟩ := (ok.1 _ _ l).2 _ m
    exact (absent _ u).elim
  exact ⟨fun _ => b.symm,fun m => (not_self V _ (a ▸ m)).elim⟩

end
end IU11121.Spectra.FreshRows
