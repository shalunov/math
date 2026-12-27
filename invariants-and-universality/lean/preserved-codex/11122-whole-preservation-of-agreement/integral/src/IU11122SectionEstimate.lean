import IU11122StripBounds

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

def TailStrip (V : ZFCModel.{0}) (α k n u : V.obj) :=
  ∀ i x, V.mem i n → ¬V.mem i k → V.atPair α i x →
    ∀ t z, V.mem t u → V.mem z u → (V.mem t x ↔ V.mem z x)

theorem dTailStrip (V : ZFCModel.{0}) (α k n u : Nat) :
    V.D (fun s => TailStrip V (s α) (s k) (s n) (s u)) := by
  unfold TailStrip
  int16410

theorem section_estimate (pr : Probability V.toSets S c η) (pb : Probability V.toSets Y δ ν)
    (te : FeeTable V c δ e) (lin : FeeLinear V c δ e) (se : StripLaw V c δ η ν α β n e)
    (ma : V.Map α V.omega c) (mn : V.mem n V.omega) (mh : V.mem h c)
    (mv : V.mem v δ) (cr : Cut V.toSets r)
    (pts : ∀ z, V.mem z h → ∀ w, V.mem w δ → Misses V α β n z v w →
      MassOrder V p (V.app ν w) r) :
    ∃ w, RectProduct V (V.app η h) r w ∧ MassOrder V p (fee V e h v) w := by
  have ind := V.induct (push c (push h (push α (push n (push η (push e (push v (push r (V.env p)))))))))
    (fun s => ∀ u, V.mem u (s 1) → V.sub u (s 2) → TailStrip V (s 3) (s 0) (s 4) u →
        StripBound V (s 5) (s 6) u (s 7) (s 8) (s 9))
    (by repeat' first | apply dStripBound | apply dTailStrip | apply D.every | apply D.imp | apply D.atom)
  apply (strip_bound_iff pr te mh mv).mp
  suffices goal : ∀ u, V.mem u c → V.sub u h → TailStrip V α n n u → StripBound V η e u v r p from
    goal _ mh (fun _ m => m) (fun _ _ m no => (no m).elim)
  apply ind _ _ _ mn
  · intro u mu sub tail
    change TailStrip V α V.empty n u at tail
    apply (strip_bound_iff pr te mu mv).mpr
    obtain ⟨w,pw⟩ := rect_set (V.app η u) r
    refine ⟨_,pw,?_⟩
    change MassOrder V p (fee V e u v) w
    by_cases eu : u = V.empty
    · subst u
      have eq := rect_flip (pr.2.2.1 _ mu) cr pw
      rw [pr.2.2.2.1] at eq
      rw [rect_empty_right eq,lin.empty te pr.1 mv]
      exact ⟨fun _ _ m => m,fun _ _ m => m⟩
    obtain ⟨z,mz⟩ := inhabited_of_ne (V:=V) eu
    obtain ⟨b,mb,miss,prod⟩ := (strip_read pr pb te).mp se _ _ z mu mv
      (fun i x mi ei t mt => tail i x mi (V.laws.empty_spec i) ei t z mt mz)
    obtain ⟨lo,hi⟩ := pts z (sub z mz) _ mb miss
    exact ⟨fun f => rect_inclusion prod pw (fun _ m => m) (lo f),
      fun f => rect_inclusion pw prod (fun _ m => m) (hi f)⟩
  intro k mk ih u mu sub tail
  change ∀ u, V.mem u c → V.sub u h → TailStrip V α k n u → StripBound V η e u v r p at ih
  change TailStrip V α (V.succ k) n u at tail
  obtain ⟨i,d,mi,md,cap,dif⟩ := split_events pr.1 mu (ma.2 _ mk).1
  refine combine_bounds pr te lin mi md mu mv cr (pieces_split cap dif)
    (ih _ mi (fun _ m => sub _ ((cap _).mp m).1) ?_)
    (ih _ md (fun _ m => sub _ ((dif _).mp m).1) ?_)
  · intro j x mj no ex t z mt mz
    obtain ⟨ut,xt⟩ := (cap _).mp mt
    obtain ⟨uz,xz⟩ := (cap _).mp mz
    by_cases eq : j=k
    · subst j
      rw [← map_at ma ex]
      exact ⟨fun _ => xz,fun _ => xt⟩
    exact tail j x mj (fun m => ((V.mem_succ _ _).mp m).elim no eq) ex _ _ ut uz
  intro j x mj no ex t z mt mz
  obtain ⟨ut,xt⟩ := (dif _).mp mt
  obtain ⟨uz,xz⟩ := (dif _).mp mz
  by_cases eq : j=k
  · subst j
    rw [← map_at ma ex]
    exact ⟨fun m => (xt m).elim,fun m => (xz m).elim⟩
  exact tail j x mj (fun m => ((V.mem_succ _ _).mp m).elim no eq) ex _ _ ut uz

end
end IU11122
