import IU11121RowsBitWalk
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

theorem PickTrial.det (a : PickTrial V p f z n) (b : PickTrial V p f z m) : n = m := by
  rcases V.omega_ord.2.2 n m a.1 b.1 with h|h|h
  · exact h
  · exact (b.2.2 n h a.2.1).elim
  exact (a.2.2 m h b.2.1).elim

theorem Recorded.trial (data : Recorded V J f p z F) (mp : V.Map p T A)
    (mz : V.Map z L V.two) (rows : ∀ n, V.mem n V.omega → V.Map (V.app f n) J L) :
    ∃ n w, PickTrial V p f z n ∧ V.Map w J V.two ∧
      RowView V J (V.app f n) z w ∧ MatchesTape V p T F w := by
  obtain ⟨U,_,mu,h⟩ := data
  have e : U = T := V.laws.ext _ _ fun s =>
    ⟨fun m => (pair_domain mp (mu.2 _ m).2).1,fun m => (pair_domain mu (mp.2 _ m).2).1⟩
  subst U
  obtain ⟨n,w,mn,mw,row,h,run,miss⟩ := h
  refine ⟨n,w,⟨mn,(reaches_iff mp (rows _ mn) mz mw row).mpr run,?_⟩,mw,row,h⟩
  intro a ma live
  have m := rows _ (V.omega_ord.1 _ mn _ ma)
  obtain ⟨u,mu,ev⟩ := IU11122.compose_internal m mz
  have v : RowView V J (V.app f a) z u := fun _ h => (ev _ h).symm
  exact miss a u ma mu v ((reaches_iff mp m mz mu v).mp live)

theorem Recorded.digit (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tr : InternalTree.Tree V.toSets κ Φ N p T r)
    (gen : Generic (InternalTree.order V.toSets κ Φ N) G₀)
    (bc : BaseChange V W ι) (mat : GenericMatrix V G₀ W ι T₁)
    (mp : p ∈ G₀) (sq : V.Product V.omega V.omega J)
    {z L f : W.obj}
    (data : Recorded W (ι J) f (ι p) z T₁) (mz : W.Map z L W.two)
    (rows : ∀ n, W.mem n W.omega → W.Map (W.app f n) (ι J) L) (a : W.obj) :
    W.mem a T₁ ↔ ReadDigit W (ι p) f z a := by
  obtain ⟨_,m⟩ := tr.1
  obtain ⟨n,w,pick,mw,row,hit⟩ := data.trial (bc.map m) mz rows
  rw [Matched.graph std sc tr gen bc mat mp sq mw hit]
  have b := bc.map m
  constructor
  · rintro ⟨s,ms,ma,matchW⟩
    exact ⟨n,s,pick,⟨_,(b.2 _ ms).2⟩,ma,(bit_walk b (rows _ pick.1) mz mw row).mpr matchW⟩
  rintro ⟨u,s,ok,⟨_,e⟩,ma,walk⟩
  obtain rfl := pick.det ok
  exact ⟨s,(pair_domain b e).1,ma,(bit_walk b (rows _ pick.1) mz mw row).mp walk⟩

end
end IU11121.Spectra.FreshRows
