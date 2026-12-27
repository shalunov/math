import IU11122MarkedPrefixes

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

theorem box_exhaustion (cut : SignedCut V y) :
    ∃ n : N V, OpenTest V (minusQ (n+1) 1) (plusQ (n+1) 1) y := by
  obtain ⟨l,ml⟩ := cut.1
  obtain ⟨r,sr,nr⟩ := cut.2.1
  have sr0 := sr
  obtain ⟨a,b,hb,la⟩ := (cut.2.2.1 _ ml).1
  obtain ⟨u,v,hv,ru⟩ := id sr
  let n := a+u
  have hn := next_pos n
  have left : SignedLT V (minusQ (n+1) 1) l := by
    rcases la with rfl|⟨_,rfl⟩
    · exact lt_mp _ _ _ _
    apply (lt_mm N.one_pos hb).mpr
    rw [mul_one]
    have le : a ≤ n := le_add_of_nonneg_right (N.nonneg _)
    exact (le.trans_lt (plus_incr _ N.one_pos)).trans_le
      (by simpa using mul_le_mul_of_nonneg_left (ge_one hb) hn.le)
  have right : SignedLT V r (plusQ (n+1) 1) := by
    rcases ru with rfl|⟨_,rfl⟩
    · apply (lt_pp hv N.one_pos).mpr
      rw [mul_one]
      have le : u ≤ n := le_add_of_nonneg_left (N.nonneg _)
      exact (le.trans_lt (plus_incr _ N.one_pos)).trans_le
        (by simpa using mul_le_mul_of_nonneg_left (ge_one hv) hn.le)
    exact lt_mp _ _ _ _
  exact ⟨n,cut.2.2.2 _ _ (sign_minus hn N.one_pos) ml left,r,
    lessQ_iff.mpr ⟨sr0,sign_plus _ N.one_pos,right⟩,nr⟩

theorem box_hit_band (cut : SignedCut V y)
    (hit : OpenTest V (minusQ B 1) (plusQ B 1) y) : BoxBand B y := by
  obtain ⟨left,s,lt,no⟩ := hit
  exact ⟨left,fun m => no (cut.2.2.2 _ _ (lessQ_iff.mp lt).1 m (lessQ_iff.mp lt).2.2)⟩

theorem clipped_open (hs : ∀ y, V.mem y S ↔ SignedCut V y)
    (rc : Rays V S c) (law : SignedRayLaw V S c η)
    (ma : V.mem a c) (zero : V.app η a = V.empty) (sub : V.sub Z a)
    (hb : 0 < B) (hm : 0 < M) :
    ∃ u, V.mem u c ∧ OpenOnLine V S u ∧ Small V η u (M*boxScale B).val ∧
      (∀ y, V.mem y u → OpenTest V (minusQ B 1) (plusQ B 1) y) ∧
      ∀ y, V.mem y Z → OpenTest V (minusQ B 1) (plusQ B 1) y → V.mem y u := by
  obtain ⟨o,mo,op,zo,sm⟩ := null_open_enclosure hs rc law ma zero sub
    (times_pos hm (box_scale_pos B))
  obtain ⟨v,⟨mv,hv⟩,_⟩ := open_event_unique rc (minusQ B 1) (plusQ B 1)
  have lt : LessQ V (minusQ B 1) (plusQ B 1) :=
    lessQ_iff.mpr ⟨sign_minus hb N.one_pos,sign_plus _ N.one_pos,lt_mp _ _ _ _⟩
  have ov : OpenOnLine V S v := fun _ _ m =>
    ⟨_,_,lt,((hv _).mp m).2,fun _ sz hit => (hv _).mpr ⟨sz,hit⟩⟩
  obtain ⟨f,mf,ef⟩ := event_intersections rc.1 mv
  have cap := ef o mo
  have mu := (mf.2 _ mo).1
  exact ⟨_,mu,open_line_cap hs op ov cap,
    small_lower law.1 mu mo (fun _ m => ((cap _).mp m).1) sm,
    fun _ m => ((hv _).mp ((cap _).mp m).2).2,fun y my h =>
      (cap _).mpr ⟨zo y my,(hv _).mpr ⟨(V.laws.power_spec _ _).mp
        (rc.1.1 _ ma) _ (sub _ my),h⟩⟩⟩

end
end IU11122
