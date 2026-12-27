import IU11122RemoveRectangle

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

variable {δ α β : V.obj}

/-- On a homogeneous slice, all base points see the same side of each
of the first n rectangle tests. The representative may lie outside it. -/
def HomogeneousStrip (V : ZFCModel.{0}) (α n u z : V.obj) :=
  ∀ i x, V.mem i n → V.atPair α i x → ∀ t, V.mem t u → (V.mem t x ↔ V.mem z x)

def Misses (V : ZFCModel.{0}) (α β n z v w : V.obj) :=
  ∀ t, V.mem t w ↔ V.mem t v ∧ ∀ i x y, V.mem i n → V.atPair α i x →
    V.atPair β i y → V.mem z x → ¬ V.mem t y

def StripLaw (V : ZFCModel.{0}) (c δ η ν α β n e : V.obj) :=
  ∀ u v z, V.mem u c → V.mem v δ → HomogeneousStrip V α n u z →
    ∃ w a b d, V.mem w δ ∧ Misses V α β n z v w ∧ V.atPair η u a ∧
      V.atPair ν w b ∧ Entry V e u v d ∧ RectProduct V a b d

theorem dHomogeneousStrip (V : ZFCModel.{0}) (α n u z : Nat) :
    V.D (fun s => HomogeneousStrip V (s α) (s n) (s u) (s z)) := by
  unfold HomogeneousStrip
  int16410

theorem dMisses (V : ZFCModel.{0}) (α β n z v w : Nat) :
    V.D (fun s => Misses V (s α) (s β) (s n) (s z) (s v) (s w)) := by
  unfold Misses
  int16410

theorem dStripLaw (V : ZFCModel.{0}) (c δ η ν α β n e : Nat) :
    V.D (fun s => StripLaw V (s c) (s δ) (s η) (s ν) (s α) (s β) (s n) (s e)) := by
  unfold StripLaw
  repeat' first | apply dHomogeneousStrip | apply dMisses | apply dRectProduct | apply dEntry | apply D.atPair | apply D.every | apply D.imp | apply D.atom | apply D.some | apply D.both

theorem strip_read (a : Probability V.toSets S c η) (b' : Probability V.toSets Y δ ν)
    (te : FeeTable V c δ e) :
    StripLaw V c δ η ν α β n e ↔ ∀ u v z,
      V.mem u c → V.mem v δ → HomogeneousStrip V α n u z →
      ∃ w, V.mem w δ ∧ Misses V α β n z v w ∧
        RectProduct V (V.app η u) (V.app ν w) (fee V e u v) := by
  obtain ⟨_,ma⟩ := a.2.1
  obtain ⟨_,mb⟩ := b'.2.1
  constructor
  · intro law u v z mu mv same
    obtain ⟨w,_,_,_,mw,miss,x,y,h,prod⟩ := law u v z mu mv same
    exact ⟨w,mw,miss,by rw [map_at ma x,map_at mb y,te.eq h]; exact prod⟩
  intro law u v z mu mv same
  obtain ⟨w,mw,miss,prod⟩ := law u v z mu mv same
  exact ⟨w,_,_,_,mw,miss,(ma.2 _ mu).2,(mb.2 _ mw).2,te.entry mu mv,prod⟩

theorem missed_step (ma : V.Map α V.omega c) (mb : V.Map β V.omega δ)
    (mn : V.mem n V.omega) :
    Misses V α β (V.succ n) z v w ↔
    ∀ t, V.mem t w ↔ V.mem t v ∧ (V.mem z (V.app α n) → ¬V.mem t (V.app β n)) ∧
      ∀ i x y, V.mem i n → V.atPair α i x → V.atPair β i y → V.mem z x → ¬V.mem t y := by
  apply forall_congr'
  intro t
  refine iff_congr Iff.rfl (and_congr_right fun _ => ⟨fun all =>
    ⟨all n _ _ ((V.mem_succ _ _).mpr (.inr rfl)) (ma.2 _ mn).2 (mb.2 _ mn).2,
      fun i x y mi => all i x y ((V.mem_succ _ _).mpr (.inl mi))⟩,?_⟩)
  rintro ⟨step,prior⟩ i x y mi ex ey
  rcases (V.mem_succ _ _).mp mi with m|rfl
  · exact prior _ _ _ m ex ey
  rw [← map_at ma ex,← map_at mb ey]
  exact step

end
end IU11122
