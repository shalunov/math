import IU11121RowsTapeMove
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

theorem UniversalCode.asD {B : ∀ M : ZFCModel.{0}, (ℕ → M.obj) → Prop}
    (code : UniversalCode B) (std : StandardApp V) : V.D (B V) := by
  obtain ⟨φ,h⟩ := code
  exact ⟨φ,h V std⟩

theorem pendingLimitD (std : StandardApp V) (F n G C L h f i S w : ℕ) :
    V.D (fun z => ∃ K, V.atPair (z F) (z n) K ∧
      Pending V (z G) (z C) K (z L) (z h) (z f) (z i) (z S) (z w)) := by
  apply D.some
  apply D.both
  · apply D.atPair
  exact (UniversalCode.pendingC (G+1) (C+1) 0 (L+1) (h+1) (f+1) (i+1) (S+1) (w+1)).asD std

theorem pending_limit (std : StandardApp V) (oi : V.Ordinal i)
    (cnt : V.AtMost I V.omega) (mh : V.Map h I A)
    (sub : ∀ j, V.mem j I → V.sub (V.app h j) L)
    (start : ∃ z, InClosure V L S z)
    (prior : ∀ j, V.mem j I → V.mem j i →
      ∃ y, TapeValue V G C f j y ∧ Pending V G C I L h f j S y ∧
        ∀ t, TapeValue V G C f j t → t = y) :
    ∃ z, Pending V G C I L h f i S z := by
  obtain ⟨D₁,cap⟩ := intersection V.laws I i
  have sm := ZFCModel.trans (sub_bound (show V.sub D₁ I from fun _ m => ((cap _).mp m).1)) cnt
  obtain ⟨F,win⟩ := finite_windows sm
  obtain ⟨Z,sp⟩ := V.map_space L V.two
  obtain ⟨R,rr⟩ := V.relate V.omega Z
    (push F (push G (push C (push L (push h (push f (push i (V.env S))))))))
    (fun z => ∃ K, V.atPair (z 2) (z 0) K ∧
      Pending V (z 3) (z 4) K (z 5) (z 6) (z 7) (z 8) (z 9) (z 1))
    (by apply pendingLimitD std)
  change V.Rel V.omega Z R (fun n w => ∃ K, V.atPair F n K ∧ Pending V G C K L h f i S w) at rr
  obtain ⟨U,pf,cof⟩ := cofinal_ultra rr (by
    intro n mn
    have fin := win.2.1 _ mn
    have ij (j) (m : V.mem j (V.app F n)) := (cap _).mp (fin.1 _ m)
    rcases finite_last oi (fun _ m => (ij _ m).2) fin.2 with e|⟨j,mj,last⟩
    · obtain ⟨z,mz⟩ := start
      exact ⟨z,(sp _).mpr mz.1,_,(win.1.2 _ mn).2,mz,
        fun _ m => (V.laws.empty_spec _ (e ▸ m)).elim⟩
    obtain ⟨m,k⟩ := ij _ mj
    obtain ⟨y,ty,py,_⟩ := prior _ m k
    refine ⟨y,(sp _).mpr py.1.1,_,(win.1.2 _ mn).2,py.1,?_⟩
    intro t mt _
    rcases last t mt with a|rfl
    · exact py.2 _ (ij _ mt).1 a
    exact ⟨y,_,(mh.2 _ m).2,ty,fun _ _ => rfl⟩)
  obtain ⟨z,mz,sel⟩ := point sp pf
  refine ⟨z,⟨(sp _).mp mz,?_⟩,?_⟩
  · intro K fin
    obtain ⟨B,mb,agree⟩ := finite_test sp pf.1 mz sel fin
    obtain ⟨_,w,_,_,_,⟨_,_,wc,_⟩,wb⟩ := cof _ mb _ V.laws.infinity.1.1
    obtain ⟨x,mx,e⟩ := wc.2 _ fin
    exact ⟨x,mx,fun _ m => (e _ m).trans (agree _ wb _ m)⟩
  intro j mj ji
  obtain ⟨y,ty,_,uniq⟩ := prior j mj ji
  refine ⟨y,_,(mh.2 _ mj).2,ty,?_⟩
  intro a ma
  obtain ⟨n,mn,high⟩ := win.2.2 _ (Forcing.finite_singleton V.laws ((cap _).mpr ⟨mj,ji⟩))
  obtain ⟨B,mb,agree⟩ := sel _ (sub _ mj _ ma)
  obtain ⟨l,w,ml,nl,_,⟨K,mk,_,pw⟩,wb⟩ := cof _ mb _ mn
  have m := high _ ml nl _ ((singleton_iff V.laws _ _).mpr rfl)
  rw [map_at win.1 mk] at m
  obtain ⟨t,H,atH,tt,eq⟩ := pw _ m ji
  rw [uniq _ tt,← map_at mh atH] at eq
  exact (agree _ wb).symm.trans (eq _ ma)

end
end IU11121.Spectra.FreshRows
