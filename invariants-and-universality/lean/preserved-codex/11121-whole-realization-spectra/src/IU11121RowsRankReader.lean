import IU11121RowsStreamFull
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
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11122

theorem bit_observation (sig : Sigma V.toSets X b) (alg : Algebra V J Y c) (en : Enumerated V J)
    (mf : V.Map f X Y)
    (obs : ∀ n, V.mem n J → Observed V X b (fun z => V.atPair (V.app f z) n V.one)) :
    Meas V.toSets X b Y c f := by
  refine basic_meas alg sig mf ?_
  rintro A ⟨s,v,fs,mv,cy⟩
  let rel : GroundRelation V := fun a n y => V.mem n (a 0) →
    (V.atPair (a 1) n (a 2) ↔ ∃ w, V.atPair (a 3) y w ∧ V.atPair w n (a 2))
  have dr : InternallyCodedRelation V rel := by
    intro idx n y
    unfold rel
    sets16410
  have val (y) (my : V.mem y X) (n) :
      (∃ w, V.atPair f y w ∧ V.atPair w n V.one) ↔ V.atPair (V.app f y) n V.one :=
    ⟨fun ⟨_,e,h⟩ => (map_at mf e).symm ▸ h,fun h => ⟨_,(mf.2 _ my).2,h⟩⟩
  obtain ⟨E,me,read⟩ := obs_all sig en dr
    (push s (push v (push V.one (V.env f)))) (by
      intro n mn
      apply obs_imp sig
      by_cases h : V.atPair v n V.one
      · exact obs_congr (obs _ mn) fun y my => (val _ my n).symm.trans (iff_true_left h).symm
      exact obs_congr (obs_not sig (obs _ mn)) fun y my =>
        (not_congr (val _ my n).symm).trans (iff_false_left h).symm)
  refine ⟨E,me,?_⟩
  intro y
  by_cases my : V.mem y X
  · have m := (mf.2 _ my).1
    have z := (alg.1 _).mp m
    rw [read _ my,cy,and_iff_right my,and_iff_right m]
    constructor
    · intro r j mj
      have t : V.atPair v j V.one ↔ V.atPair (V.app f y) j V.one :=
        (r j (fs.1 _ mj) mj).trans (val _ my j)
      rw [← binary_value mv mj,← binary_value z (fs.1 _ mj)] at t
      rcases (two_iff V.laws _).mp (mv.2 _ mj).1 with h|h
      · rcases (two_iff V.laws _).mp (z.2 _ (fs.1 _ mj)).1 with k|k
        · exact k.trans h.symm
        exact k.trans (t.mpr k).symm
      exact (t.mp h).trans h.symm
    intro r j mj ms
    exact (binary_value mv ms).symm.trans
      ((iff_of_eq (congrArg (· = V.one) (r _ ms).symm)).trans
        ((binary_value z mj).trans (val _ my _).symm))
  exact iff_of_false (fun h => my (event_subset sig me _ h)) (fun h => my h.1)

def ReadAt (V : ZFCModel.{0}) (Q x l n t o : V.obj) :=
  ∃ q, V.mem q Q ∧ ∃ r, V.mem r Q ∧ V.mem q t ∧ ¬ V.mem r t ∧
    ∀ z u, V.mem z x → V.atPair l z u → V.mem q u → ¬ V.mem r u → V.atPair z n o

theorem rank_reader (law : Data V V.omega Y b c g μ) (rank : Ranks V Y b μ l)
    (bi : BorelI V.toSets i B) (unit : OpenUnit V (V.app μ Y) i) :
    ∃ f, Meas V.toSets i B Y b f ∧ ∀ w, Recurrent V w → V.app f (V.app l w) = w := by
  obtain ⟨Q,a,rq,ma,oa⟩ := IU11122.ratio_codes V
  obtain ⟨r,rd⟩ := V.relate i Y (push V.omega (push V.one (push Q (push Y (V.env l)))))
    (fun z => ∀ n, V.mem n (z 2) →
      (V.atPair (z 1) n (z 3) ↔ ReadAt V (z 4) (z 5) (z 6) n (z 0) (z 3)))
    (by unfold ReadAt; sets16410)
  obtain ⟨f,mf,ev⟩ := select rd (by
    intro t _
    obtain ⟨s,rs⟩ := V.relate V.omega V.two (push V.one (push Q (push Y (push l (V.env t)))))
      (fun z => z 1 = z 2 ↔ ReadAt V (z 3) (z 4) (z 5) (z 0) (z 6) (z 2))
      (by unfold ReadAt;sets16410)
    obtain ⟨w,mw,ew⟩ := select rs (by
      intro n _
      by_cases h : ReadsHigh V Q Y l n t
      · exact ⟨V.one,(two_iff V.laws _).mpr (.inr rfl),iff_of_true rfl h⟩
      exact ⟨V.empty,(two_iff V.laws _).mpr (.inl rfl),iff_of_false (one_ne V.laws).symm h⟩)
    exact ⟨w,(law.alg.1 _).mpr mw,fun n mn => (binary_value mw mn).symm.trans (ew n mn)⟩)
  refine ⟨f,bit_observation bi.2.1 law.alg (enumerate_nat V) mf ?_,?_⟩
  · intro n mn
    exact obs_congr (obs_high bi ⟨a,ma,oa⟩ Y l n) fun _ m => (ev _ m _ mn).symm
  intro w recw
  have m := (unit _).mpr (rank_inside law rank recw)
  exact path_equal ((law.alg.1 _).mp (mf.2 _ m).1) recw.1
    (fun _ mn => (ev _ m _ mn).trans (high_iff law rank rq recw mn))

end
end IU11121.Spectra.FreshRows
