import IU11121RowsReadingScheme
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

def StreamTag (V : ZFCModel.{0}) (φ : Formula) (J C E e A X S q p τ c z : V.obj) :=
  ∃ n y t x w F D L Y, z = V.ordered x t ∧ t = V.ordered n y ∧ V.mem n V.omega ∧ V.mem x V.two ∧
    PanelRow V φ J C E e A X S q n F D L Y ∧ V.mem y L ∧ V.atPair Y y w ∧
    Possible V c e p τ n x w

theorem streamTagD (V : ZFCModel.{0}) (φ : Formula) (J C E e A X S q p τ c z : Nat) :
    V.D (fun s => StreamTag V φ (s J) (s C) (s E) (s e) (s A) (s X) (s S) (s q)
      (s p) (s τ) (s c) (s z)) := by
  unfold StreamTag
  repeat' first | apply panelRowD | apply dPossible | apply D.orderedEq | apply D.atom |
    apply D.atPair | apply D.some | apply D.both | apply liftatom | apply tIndex |
    apply tOmega | apply tSucc | apply tEmpty

theorem StreamTag.inside (h : StreamTag V φ J C E e A X S q p τ c z)
    (box : SignalBox V K A B) (sub : V.sub S K) (bit : V.sub V.two K) :
    V.mem z B := by
  obtain ⟨n,y,t,x,_,F,_,_,_,rfl,rfl,mn,mx,⟨_,s,fin,tab,_⟩,m,_⟩ := h
  exact box.has (bit _ mx) mn (join_sub (V:=V) s sub) fin (tab.2.1 _ m)

def StreamSignals (V : ZFCModel.{0}) (φ : Formula) (J C E e A X S q p τ c T : V.obj) :=
  ∀ z, V.mem z T ↔ StreamTag V φ J C E e A X S q p τ c z

theorem stream_signals (alph : V.AtMost A V.omega) (small : V.AtMost S V.omega)
    (sub : V.sub S K) (bit : V.sub V.two K) (box : SignalBox V K A B)
    (φ : Formula) (J C E e X q p τ c : V.obj) :
    ∃ T, V.sub T B ∧ V.AtMost T V.omega ∧ StreamSignals V φ J C E e A X S q p τ c T := by
  obtain ⟨T,rd⟩ := V.cut B (push J (push C (push E (push e (push A (push X
    (push S (push q (push p (push τ (V.env c)))))))))))
    (fun z => StreamTag V φ (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9)
      (z 10) (z 11) (z 0)) (by apply streamTagD)
  have h : StreamSignals V φ J C E e A X S q p τ c T :=
    fun _ => ⟨fun m => ((rd _).mp m).2,fun m => (rd _).mpr ⟨m.inside box sub bit,m⟩⟩
  have mt : V.mem V.two V.omega :=
    V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  obtain ⟨I,si,u⟩ := countable_pair_union small (sub_bound (V.omega_ord.1 _ mt))
  obtain ⟨Y,sy,y⟩ := countable_signal_box si alph
  exact ⟨T,fun _ m => ((rd _).mp m).1,ZFCModel.trans (sub_bound (fun _ m =>
    ((h _).mp m).inside y (fun _ t => (u _).mpr (.inl t))
      (fun _ t => (u _).mpr (.inr t)))) sy,h⟩

end
end IU11121.Spectra.FreshRows
