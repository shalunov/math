import IU11121RowsFiniteNumbers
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

def PossibleMember (V : ZFCModel.{0}) (A R q τ x : V.obj) :=
  ∃ σ, Checked V A x σ ∧
    ¬ Interpret V R (push σ (V.env τ)) (stableSentence (.imp (.mem 0 1) .bot)) q

theorem dPossibleMember (V : ZFCModel.{0}) (A R q τ x : Nat) :
    V.D (fun z => PossibleMember V (z A) (z R) (z q) (z τ) (z x)) := by
  unfold PossibleMember
  apply D.some
  apply D.both
  · apply dChecked
  apply D.neg
  refine (dInterpret V (stableSentence (.imp (.mem 0 1) .bot)) (R+1) (q+1)
    (push 0 (fun _ => τ+1))).congr ?_
  intro s
  have eq : (fun i => s (push 0 (fun _ => τ+1) i)) = push (s 0) (V.env (s (τ+1))) := by
    funext i
    cases i <;> rfl
  rw [eq]

theorem possible_member [Countable V.obj] (P : Presentation O) (hq : O.valid q) :
    PossibleMember V P.carrier P.edges q τ x ↔
      ∃ (G : Set V.obj) (g : Generic O G), q ∈ G ∧ g.mem (check P g x) (g.name τ) := by
  constructor
  · rintro ⟨σ,ck,no⟩
    by_contra none
    apply no
    apply (always_iff P hq _ _).mpr
    intro G g m yes
    exact none ⟨G,g,m,by rw [check_eq P g ck]; exact yes⟩
  rintro ⟨G,g,m,yes⟩
  obtain ⟨σ,ck⟩ := labels_total V P.carrier x
  refine ⟨σ,ck,fun no => ?_⟩
  rw [check_eq P g ck] at yes
  exact (always_iff P hq _ _).mp no G g m yes

theorem all_possible [Countable V.obj] (P : Presentation O)
    (h : ∀ z, Forcing.Refines O z q → PossibleMember V P.carrier P.edges z τ x)
    (g : Generic O G₀) (m : q ∈ G₀) : g.mem (check P g x) (g.name τ) := by
  obtain ⟨σ,ck⟩ := labels_total V P.carrier x
  rw [check_eq P g ck]
  by_contra no
  obtain ⟨a,ma,neg⟩ := (g.truth (push σ (V.env τ)) (.imp (.mem 0 1) .bot)).mp no
  obtain ⟨z,_,zq,za⟩ := g.directed _ m _ ma
  obtain ⟨G,u,mz,yes⟩ := (possible_member P zq.1).mp (h z zq)
  rw [check_eq P u ck] at yes
  exact (u.truth (push σ (V.env τ)) (.imp (.mem 0 1) .bot)).mpr
    ⟨a,u.weaker _ mz _ za,neg⟩ yes

end
end IU11121.Spectra.FreshRows
