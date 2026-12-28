import IU11121RowsRootPatch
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

variable {Z' b' c' g' μ' O₁ a' : W.obj}

variable {book' : ScaleBook it} {gi : Generic it.order G₀}

variable {D' Y' F' y' r' S' : W.obj}

theorem positive_varies (std : StandardApp V) (law : Data V J Y b c g μ)
    (pos : IU11121.Positive V.toSets b μ S) (mh : V.Map h V.omega J)
    (ih : V.InjOn h V.omega) (y : V.obj)
    (agree : ∀ z, V.mem z S → ∀ i, V.mem i V.omega → V.app z (V.app h i) = V.app y i) : False := by
  obtain ⟨X,d,e,f,ν,Q⟩ := Data.for_bits V V.omega
  obtain ⟨l,rk⟩ := Q.rank_map
  obtain ⟨p,ln⟩ := lens_of Q.alg.1 law.alg.1 mh ih
  obtain ⟨H,ch,hs,ph⟩ := compact_part law pos
  obtain ⟨B,pb,_,im⟩ := positive_lens_image std law Q ln (V.refl_bound _) ch ph
  have ne : B ≠ V.empty := by rintro rfl;exact pb.2 Q.empty
  obtain ⟨a,ma⟩ := inhabited_of_ne (V:=V) ne
  have ax := Q.sub pb.1 _ ma
  have eq (x) (mx : V.mem x B) (i) (mi : V.mem i V.omega) : V.app x i = V.app y i := by
    obtain ⟨_,z,mz,rfl⟩ := (im _).mp mx
    exact (ln.view _ (law.sub ph.1 _ mz) _ mi).trans (agree _ (hs _ mz) _ mi)
  apply pb.2
  apply rank_atomless Q rk (rank_cut Q rk ax) (rank_le_full Q rk ax) pb.1
  intro x mx
  exact congrArg (V.app l) (V.map_ext ((Q.alg.1 _).mp (Q.sub pb.1 _ mx)) ((Q.alg.1 _).mp ax)
    (fun _ m => (eq _ mx _ m).trans (eq _ ma _ m).symm))

theorem positive_mismatch (std : StandardApp V) (law : Data V J Y b c g μ)
    (pos : IU11121.Positive V.toSets b μ S) (mh : V.Map h V.omega J)
    (ih : V.InjOn h V.omega) (y : V.obj) :
    ∃ i B, V.mem i V.omega ∧ IU11121.Positive V.toSets b μ B ∧ V.sub B S ∧
      ∀ z, V.mem z B → V.app z (V.app h i) ≠ V.app y i := by
  obtain ⟨R,r⟩ := V.relate V.omega b (push S (push h (V.env y)))
    (fun a => ∀ z, V.mem z (a 1) ↔ V.mem z (a 2) ∧
      ¬ V.app z (V.app (a 3) (a 0)) = V.app (a 4) (a 0)) (by solveTree11121 std)
  obtain ⟨p,mp,ev⟩ := select r (by
    intro i mi
    let j := V.app h i
    have mj := (mh.2 _ mi).1
    obtain ⟨A,cut⟩ := V.cut Y (push j (V.env (V.app y i)))
      (fun s => ¬ V.app (s 0) (s 1) = s 2) (by solveTree11121 std)
    change ∀ z, V.mem z A ↔ V.mem z Y ∧ V.app z j ≠ V.app y i at cut
    have loc : Local V J Y A := by
      refine ⟨fun _ m => ((cut _).mp m).1,V.singleton j,
        ⟨fun _ m => ((singleton_iff V.laws _ _).mp m).symm ▸ mj,fin_single V j⟩,?_⟩
      intro z w mz mw eq
      have E := map_at ((law.alg.1 _).mp mz)
        ((eq j _ ((singleton_iff V.laws _ _).mpr rfl)).mpr (((law.alg.1 _).mp mw).2 _ mj).2)
      rw [cut,cut,E,and_iff_right mz,and_iff_right mw]
    obtain ⟨B,cap⟩ := intersection V.laws S A
    refine ⟨B,law.cap pos.1 (law.field ((law.led.1 _).mpr loc)) cap,fun z => ?_⟩
    change V.mem z B ↔ V.mem z S ∧ V.app z j ≠ V.app y i
    rw [cap,cut]
    exact and_congr_right fun m => and_iff_right (law.sub pos.1 _ m))
  change ∀ i, V.mem i V.omega → ∀ z, V.mem z (V.app p i) ↔
    V.mem z S ∧ V.app z (V.app h i) ≠ V.app y i at ev
  by_contra no
  obtain ⟨A,mA,un⟩ := union_event law.alg.2.1 mp
  have zero := (null_sequence law.probability mp (fun i mi =>
    Classical.byContradiction fun ne => no ⟨_,_,mi,⟨(mp.2 _ mi).1,ne⟩,
      fun _ m => ((ev _ mi _).mp m).1,fun _ m => ((ev _ mi _).mp m).2⟩) un).2
  obtain ⟨U,dif⟩ := difference V.laws S A
  have pU : IU11121.Positive V.toSets b μ U := by
    refine ⟨law.diff pos.1 mA dif,fun z => pos.2 ?_⟩
    have sub : V.sub A S := by
      intro x mx
      obtain ⟨i,mi,m⟩ := (un _).mp mx
      exact ((ev _ mi _).mp m).1
    have e := (difference_law law.probability pos.1 mA sub dif)
    rw [zero,z] at e
    exact (IU11122.zero_add_charge e.2).symm
  apply positive_varies std law pU mh ih y
  intro z mz i mi
  obtain ⟨ms,na⟩ := (dif _).mp mz
  exact Classical.byContradiction fun n => na ((un _).mpr ⟨_,mi,(ev _ mi _).mpr ⟨ms,n⟩⟩)

end
end IU11121.Spectra.FreshRows
