import IU11122SectionWindows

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

theorem observed_subroster (sig : Sigma V.toSets S c) (mh : V.mem h c)
    {rel : GroundRelation V} (dr : InternallyCodedRelation V rel) (env : Nat → V.obj)
    (obs : ∀ i, V.mem i V.omega → Observed V S c (rel env i)) :
    ∃ f, V.Map f V.omega c ∧ ∀ i, V.mem i V.omega → ∀ z,
      V.mem z (V.app f i) ↔ V.mem z h ∧ rel env i z := by
  obtain ⟨u,hu⟩ := V.relate V.omega c (push h env)
    (fun t => ∀ z, V.mem z (t 1) ↔ V.mem z (t 2) ∧ rel (fun n => t (n+3)) (t 0) z)
    (by apply D.every; apply D.iff (D.atom V 0 2); apply D.both (D.atom V 0 6)
        exact dr (fun n => n+7) 1 0)
  change V.Rel V.omega c u (fun i w => ∀ z, V.mem z w ↔ V.mem z h ∧ rel env i z) at hu
  apply select hu
  intro i mi
  obtain ⟨e,me,read⟩ := obs _ mi
  obtain ⟨d,cap⟩ := intersection V.laws h e
  exact ⟨_,cap_event V.laws sig mh me cap,fun z =>
    (cap z).trans (and_congr_right fun m => read z ((V.laws.power_spec _ _).mp (sig.1 _ mh) z m))⟩

theorem active_axis (rc : Rays V S c) (book : OpenBook V S c J H)
    (rq : RecipeQueries V J I T q) (n : V.obj) :
    ∃ α, V.Map α V.omega c ∧ ∀ i, V.mem i V.omega → ∀ z,
      V.mem z (V.app α i) ↔ V.mem z S ∧ ActiveTag V q H n z i := by
  let R : GroundRelation V := fun s i z => ActiveTag V (s 0) (s 1) (s 2) z i
  have dr : InternallyCodedRelation V R := fun idx i z => dActiveTag V (idx 0) (idx 1) (idx 2) z i
  exact observed_subroster rc.1 rc.1.2.1 dr (push q (push H (V.env n))) fun _ mi =>
    obs_active_tag rc book rq n mi

theorem uniform_window (rc : Rays V S c) (book : OpenBook V S c J H)
    (rq : RecipeQueries V J I T q) (pr : Probability V.toSets S c η)
    (mh : V.mem h c) (hit : V.mem t (V.app η h)) (en : Enumerated V l)
    (fin : ∀ w, V.mem w l ↔ FiniteSubset V.toSets w V.omega)
    (full : ∀ z, V.mem z h → WindowHit V b μ a f q H l n z r) :
    ∃ k u, V.mem k V.omega ∧ V.mem u c ∧ V.mem t (V.app η u) ∧
      ∀ z, V.mem z u → PrefixHit V b μ a f q H l n r z k := by
  let R : GroundRelation V := fun s k z => PrefixHit V (s 0) (s 1) (s 2) (s 3) (s 4) (s 5)
    (s 6) (s 7) (s 8) z k
  have dr : InternallyCodedRelation V R := fun s k z =>
    dPrefixHit V (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) z k
  obtain ⟨g,mg,read⟩ := observed_subroster rc.1 mh dr
    (push b (push μ (push a (push f (push q (push H (push l (push n (V.env r)))))))))
    (fun k _ => obs_prefix_hit rc book rq en b μ a f n r k)
  change ∀ k, V.mem k V.omega → ∀ z, V.mem z (V.app g k) ↔
    V.mem z h ∧ PrefixHit V b μ a f q H l n r z k at read
  have inc : Inc V.toSets g := by
    intro k mk z mz
    obtain ⟨zh,w,mw,⟨sw,ch⟩,act⟩ := (read _ mk _).mp mz
    exact (read _ (V.laws.infinity.1.2 _ mk) _).mpr
      ⟨zh,w,mw,⟨fun _ m => (V.mem_succ _ _).mpr (.inl (sw _ m)),ch⟩,act⟩
  have un : UnionSeq V.toSets g h := by
    intro z
    constructor
    · intro mz
      obtain ⟨w,mw,ch,act⟩ := full _ mz
      obtain ⟨k,mk,sw⟩ := window_in_prefix ((fin _).mp mw)
      exact ⟨k,mk,(read k mk z).mpr ⟨mz,w,mw,⟨sw,ch⟩,act⟩⟩
    rintro ⟨k,mk,m⟩
    exact ((read k mk z).mp m).1
  obtain ⟨k,mk,hit'⟩ := (pr.2.2.2.2.2.2 _ _ mg inc un t).mp hit
  exact ⟨k,_,mk,(mg.2 _ mk).1,hit',fun _ m => ((read _ mk _).mp m).2⟩

end
end IU11122
