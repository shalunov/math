import IU11121RowsJointRestriction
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

def TrialEvent (V : ZFCModel.{0}) (κ : Measured.Kind) (side : Bool)
    (Φ N p T r E d C a I K Z S u b : V.obj) :=
  ∀ g, V.mem g S ↔ V.mem g Z ∧ ∃ x y f, DigitWord V N a x ∧ V.Map y a V.two ∧
    V.Map f K V.two ∧ V.sub f g ∧ JointCode V d C a I x y f ∧ WordTrial V κ side Φ N p T r E a x y u b

theorem dTrialEvent (std : StandardApp V) (κ : Measured.Kind) (side : Bool)
    (Φ N p T r E d C a I K Z S u b : Nat) :
    V.D (fun z => TrialEvent V κ side (z Φ) (z N) (z p) (z T) (z r) (z E) (z d) (z C) (z a) (z I) (z K) (z Z) (z S) (z u) (z b)) := by
  unfold TrialEvent DigitWord
  repeat' first | apply dWordTrial std | apply dJointCode std | apply D.sub | apply liftgraph | apply D.every |
    apply D.both | apply D.iff | apply D.some | apply D.atom | apply D.imp |
    apply liftatom | apply tIndex | apply tOmega | apply tTwo | apply tApp std

theorem trial_controls (ev : TrialEvent V κ side Φ N p T r E d C a I K Z S u b) :
    Controls V Z S K := by
  have move (x y) (my : V.mem y Z) (eq : ∀ i v, V.mem i K → (V.atPair x i v ↔ V.atPair y i v))
      (mx : V.mem x S) : V.mem y S := by
    obtain ⟨_,w,z,f,dw,mz,mf,fx,cf,pass⟩ := (ev _).mp mx
    refine (ev _).mpr ⟨my,w,z,f,dw,mz,mf,?_,cf,pass⟩
    intro t mt
    obtain ⟨i,mi,rfl⟩ := mf.1 _ mt
    exact (eq _ _ mi).mp (fx _ mt)
  exact fun x y mx my eq => ⟨move x y my eq,move y x mx (fun _ _ m => (eq _ _ m).symm)⟩

theorem trial_event (std : StandardApp V) (κ : Measured.Kind) (side : Bool)
    (Φ N p T r E d C a I K Z : V.obj) :
    ∃ S, TrialEvent V κ side Φ N p T r E d C a I K Z S V.one (16:Iℕ V).val := by
  obtain ⟨S,rd⟩ := V.cut Z
    (push Φ (push N (push p (push T (push r (push E (push d (push C (push a (push I (push K
      (push V.one (V.env (16:Iℕ V).val)))))))))))))
    (fun z => ∃ x y f, DigitWord V (z 2) (z 9) x ∧ V.Map y (z 9) V.two ∧ V.Map f (z 11) V.two ∧
      V.sub f (z 0) ∧ JointCode V (z 7) (z 8) (z 9) (z 10) x y f ∧
      WordTrial V κ side (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 9) x y (z 12) (z 13))
    (by
      unfold DigitWord
      repeat' first | apply dWordTrial std | apply dJointCode std | apply D.sub | apply liftgraph | apply D.every |
        apply D.both | apply D.some | apply D.atom | apply D.imp |
        apply liftatom | apply tIndex | apply tOmega | apply tTwo | apply tApp std)
  exact ⟨S,rd⟩

end
end IU11121.Spectra.FreshRows
