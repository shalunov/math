import IU11121RowsLivePrefix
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

def CanRead (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N p T E s x : V.obj) :=
  ∀ t, LivePrefix V κ Φ N p T t s → ∃ q, AboveNode V κ Φ N p t q ∧ V.atPair E q x

def AmpleWords (V : ZFCModel.{0}) (κ : Measured.Kind) (Φ N p E X : V.obj) :=
  ∀ q, InternalTree.Condition V.toSets κ Φ N q → InternalTree.Refines V.toSets q p →
    ∃ A, V.sub A X ∧ number V X ≤ 2 * number V A ∧ ∀ x, V.mem x A → V.atPair E q x

theorem dCanRead (std : StandardApp V) (κ : Measured.Kind) (Φ N p T E s x : Nat) :
    V.D (fun z => CanRead V κ (z Φ) (z N) (z p) (z T) (z E) (z s) (z x)) := by
  unfold CanRead
  repeat' first | apply dLivePrefix std | apply dAboveNode std | apply D.every | apply D.imp |
    apply D.both | apply D.some | apply D.atPair

theorem live_labels (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (cp : InternalTree.Condition V.toSets κ Φ N p)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (fin : FiniteSet V X) (amp : AmpleWords V κ Φ N p E X) (h : V.obj) :
    ∃ L, HalfLabels V κ N T h X L ∧
      ∀ s x, V.mem s T → V.mem x (V.app L s) → CanRead V κ Φ N p T E s x := by
  obtain ⟨R,rel⟩ := V.relate T (V.power X) (push X (push Φ (push N (push p (push T (V.env E))))))
    (fun z => ∀ x, V.mem x (z 1) ↔ V.mem x (z 2) ∧
      CanRead V κ (z 3) (z 4) (z 5) (z 6) (z 7) (z 0) x)
    (by repeat' first | apply dCanRead std | apply D.every | apply D.iff | apply D.both | apply D.atom)
  obtain ⟨L,ml,ev⟩ := select rel (by
    intro s _
    obtain ⟨A,rd⟩ := V.cut X (push Φ (push N (push p (push T (push E (V.env s))))))
      (fun z => CanRead V κ (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 0)) (by apply dCanRead std)
    exact ⟨A,(V.laws.power_spec _ _).mpr (fun _ m => ((rd _).mp m).1),rd⟩)
  refine ⟨L,⟨fin,?_⟩,fun s x ms mx => ((ev s ms x).mp mx).2⟩
  intro s ms _
  have sub : V.sub (V.app L s) X := (V.laws.power_spec _ _).mp (ml.2 _ ms).1
  obtain ⟨q,cq,qp,above⟩ := longest_live std sc cp tree ms
  obtain ⟨A,sA,sz,all⟩ := amp q cq qp
  have incl : V.sub A (V.app L s) := by
    intro x mx
    exact (ev _ ms x).mpr ⟨sA _ mx,fun t ht => ⟨q,above t ht,all x mx⟩⟩
  exact ⟨sub,sz.trans (mul_le_mul_of_nonneg_left (number_mono (fin_sub fin sub) incl)
    (ProductSpace.N.nonneg _))⟩

end
end IU11121.Spectra.FreshRows
