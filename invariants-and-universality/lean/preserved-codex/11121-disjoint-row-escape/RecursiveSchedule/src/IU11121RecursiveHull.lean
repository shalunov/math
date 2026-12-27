import IU11121RecursiveBorel
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

def Hull (V : ZFCModel.{0}) (D r w a s : V.obj) :=
  V.sub s D ∧ V.AtMost s w ∧ V.mem a s ∧
  ∀ e k, V.mem e s → V.atPair r e k → V.sub k s

theorem join_hulls (mf : V.Map f k (V.power D)) (sm : V.AtMost k V.omega)
    (val : ∀ e, V.mem e k → Hull V D r V.omega e (V.app f e)) :
    ∃ u, V.sub u D ∧ V.AtMost u V.omega ∧ V.sub k u ∧
      ∀ e b, V.mem e u → V.atPair r e b → V.sub b u := by
  obtain ⟨T,hT⟩ := V.relate k D (V.env f)
    (fun z => ∃ s, V.atPair (z 2) (z 0) s ∧ V.mem (z 1) s) (by sets16410)
  have rel (e x) : V.atPair T e x ↔ V.mem e k ∧ V.mem x (V.app f e) := by
    rw [rel_all hT]
    refine and_congr_right fun he => ?_
    exact ⟨fun ⟨_,_,m,h⟩ => (map_at mf m).symm ▸ h,
      fun h => ⟨(val _ he).1 _ h,_,(mf.2 _ he).2,h⟩⟩
  obtain ⟨u,hu⟩ := V.cut D (V.env T)
    (fun z => ∃ e, V.atPair (z 1) e (z 0)) (by sets16410)
  have un (x) : V.mem x u ↔ ∃ e, V.mem e k ∧ V.mem x (V.app f e) := by
    refine ⟨fun m => ?_,fun ⟨e,he,h⟩ =>
      (hu _).mpr ⟨(val _ he).1 _ h,e,(rel _ _).mpr ⟨he,h⟩⟩⟩
    obtain ⟨_,e,m⟩ := (hu x).mp m
    exact ⟨e,(rel _ _).mp m⟩
  refine ⟨u,fun _ m => ((hu _).mp m).1,
    cover_bound (r := T) ⟨V.omega_card,.inl rfl⟩ sm ?_ ?_,
    fun _ h => (un _).mpr ⟨_,h,(val _ h).2.2.1⟩,?_⟩
  · intro x hx
    obtain ⟨e,he,h⟩ := (un _).mp hx
    exact ⟨_,he,(rel _ _).mpr ⟨he,h⟩⟩
  · intro e he b hb
    exact ZFCModel.trans (sub_bound fun x m => ((rel _ _).mp ((hb _).mp m).2).2)
      (val _ he).2.1
  intro x b hx xb z hz
  obtain ⟨e,he,h⟩ := (un _).mp hx
  exact (un _).mpr ⟨e,he,(val _ he).2.2.2 _ _ h xb z hz⟩

theorem Plans.hull (pl : Plans V i p D r) (ma : V.mem a D) :
    ∃ s, Hull V D r V.omega a s := by
  obtain ⟨X,hX⟩ := V.cut D (push D (push r (V.env V.omega)))
    (fun z => ¬ ∃ s, Hull V (z 1) (z 2) (z 3) (z 0) s) (by unfold Hull; sets16410)
  by_contra bad
  obtain ⟨x,k,hx,mx,xk,dis⟩ := pl.2.2.2.2 X ⟨_,ma,(hX _).mpr ⟨ma,bad⟩⟩
  obtain ⟨sm,kd,_⟩ := pl.2.2.1 _ _ xk
  obtain ⟨T,hT⟩ := V.relate k (V.power D) (push D (push r (V.env V.omega)))
    (fun z => Hull V (z 2) (z 3) (z 4) (z 0) (z 1)) (by unfold Hull; sets16410)
  obtain ⟨f,mf,val⟩ := select hT (by
    intro e he
    have good : ∃ s, Hull V D r V.omega e s := by
      by_contra no
      exact dis _ he ((hX _).mpr ⟨kd _ he,no⟩)
    obtain ⟨s,h⟩ := good
    exact ⟨s,(V.laws.power_spec _ _).mpr h.1,h⟩)
  obtain ⟨u,ud,um,ku,closed⟩ := join_hulls mf sm val
  have sub : V.sub u (V.adjoin u x) := fun _ m => (V.adjoin_iff _ _ _).mpr (.inl m)
  refine ((hX _).mp mx).2 ⟨V.adjoin u x,fun z m =>
    ((V.adjoin_iff _ _ _).mp m).elim (ud z) (fun e => e.symm ▸ hx),add_small um x,
    (V.adjoin_iff _ _ _).mpr (.inr rfl),?_⟩
  intro e b he eb
  rcases (V.adjoin_iff _ _ _).mp he with h|rfl
  · exact join_sub (V := V) (closed _ _ h eb) sub
  rw [pl.2.1 _ _ _ eb xk]
  exact join_sub (V := V) ku sub

end
end IU11121.Spectra.Recursive
