import IU11121RowsTapePermutation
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


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

variable {L₀ L₁ Y₀ Y₁ : V.obj}

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

variable {R₀ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → Prop}

variable {R₁ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → M.obj → Prop}

variable {G' : Set V.obj} {U₃ X₃ Y₃ F₃ : W.obj}

variable {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

open IU11121 (Ratio PosRat RatLT Inc FiniteSubset Cylinder Generated Diff UnionSeq)

variable {it : MeasuredIteration V Z V.omegaTwo}

open IU11121 (Meas Pre ProdSet Probability UnionOf)

def ProbeBits (V : ZFCModel.{0}) (h S z x : V.obj) :=
  ∀ n, V.mem n V.omega →
    (V.app z (V.app h n) = V.app x n ↔ ¬V.mem (V.app h n) S)

theorem probe_unique (mh : V.Map h V.omega V.omega)
    (mz : V.Map z V.omega V.two) (mx : V.Map x V.omega V.two)
    (my : V.Map y V.omega V.two) (px : ProbeBits V h S z x) (py : ProbeBits V h S z y) : x = y := by
  apply V.map_ext mx my
  intro n mn
  have v := (mz.2 _ (mh.2 _ mn).1).1
  exact (two_state (mx.2 _ mn).1 v v (my.2 _ mn).1
    (eq_comm.trans ((px _ mn).trans (py _ mn).symm))).mpr rfl

theorem tape_route {e' d' : V.obj} (sq : ProdSet V.toSets V.two V.omega K)
    (P : Data V K X b c g μ) (Q : Data V V.omega Y e e' d' ν)
    (left : Axis V K X Y V.empty p) (h₀ : SpareMap V h) (S : V.obj) :
    ∃ r a d, V.Map r Y Y ∧ (∀ z, V.mem z Y → ProbeBits V h S z (V.app r z)) ∧
      TapeChannel V Y e ν X b μ p r a d := by
  obtain ⟨u,ln,l⟩ := left
  obtain ⟨k,mk,ik,ok,first⟩ := spare_permutation h₀ sq
  obtain ⟨v,mv,iv,_,inverse⟩ := inverse mk ik ok
  obtain ⟨w,fw⟩ := lens_of P.alg.1 Q.alg.1 mk ik
  obtain ⟨t,bw⟩ := lens_of Q.alg.1 P.alg.1 mv iv
  obtain ⟨f,mf,flip⟩ := flip_all S Q.alg.1
  obtain ⟨mm,mp⟩ := flip_law Q mf flip
  obtain ⟨a,ma,ea⟩ := IU11122.chain_meas mm (fw.meas Q P)
  obtain ⟨d,md,ed⟩ := IU11122.chain_meas (bw.meas P Q) mm
  obtain ⟨r,mr,er⟩ := IU11122.compose_internal ma.1 ln.mp
  refine ⟨r,a,d,mr,?_,ma,md,?_,?_⟩
  · intro z mz n mn
    rw [er _ mz,ln.view _ (ma.1.2 _ mz).1 n mn,ea _ mz,
      fw.view _ (mf.2 _ mz).1 _ (ln.mh.2 _ mn).1,l _ mn,first _ mn]
    exact flip z mz _ (h₀.1.2 _ mn).1
  · intro z mz
    refine ⟨?_,(er _ mz).symm⟩
    have fy := (mf.2 _ mz).1
    have re : V.app t (V.app w (V.app f z)) = V.app f z := by
      apply V.map_ext ((Q.alg.1 _).mp (bw.mp.2 _ (fw.mp.2 _ fy).1).1) ((Q.alg.1 _).mp fy)
      intro n mn
      obtain ⟨i,mi,rfl⟩ := ok _ mn
      rw [bw.view _ (fw.mp.2 _ fy).1 _ (mk.2 _ mi).1,inverse _ mi,fw.view _ fy i mi]
    rw [ed _ (ma.1.2 _ mz).1,ea _ mz,re]
    apply V.map_ext ((Q.alg.1 _).mp (mf.2 _ fy).1) ((Q.alg.1 _).mp mz)
    intro n mn
    have a := ((Q.alg.1 _).mp fy).2 n mn
    exact (two_state (((Q.alg.1 _).mp (mf.2 _ fy).1).2 _ mn).1 a.1 a.1
      (((Q.alg.1 _).mp mz).2 _ mn).1
      (eq_comm.trans ((flip _ fy n mn).trans ((flip _ mz n mn).symm.trans eq_comm)))).mpr rfl
  intro C mc zc
  obtain ⟨B,mb,pre⟩ := (fw.meas Q P).2 _ mc
  obtain ⟨A,mA,hA⟩ := mm.2 _ mb
  refine ⟨A,mA,(mp _ _ mb mA hA).symm.trans ((fw.law Q P mc pre).2.trans zc),?_⟩
  intro z
  refine (hA z).trans (and_congr_right fun m => ?_)
  rw [pre,and_iff_right (mf.2 _ m).1,ea _ m]

end
end IU11121.Spectra.FreshRows
