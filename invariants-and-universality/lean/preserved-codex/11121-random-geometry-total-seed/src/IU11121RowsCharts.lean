import IU11121RowsLaminar
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem straight_chart (sig : Sigma V.toSets i b)
    (exist : ∀ j, V.mem j V.omega → ∃ a, V.mem a b ∧
      ∀ x, V.mem x i → (V.mem x a ↔ Window V F f u j x x)) :
    ∃ A, V.Map A V.omega b ∧ Chart V F f u i A id id := by
  obtain ⟨T,hT⟩ := V.relate V.omega b (push F (push f (push u (push i (V.env V.empty)))))
    (fun z => ∀ x, V.mem x (z 5) → (V.mem x (z 1) ↔ ∃ d s t,
      V.atPair (z 2) (z 0) (V.ordered d (V.ordered s t)) ∧
      (z 4 = z 6 → Probe V (z 3) d s x) ∧ Probe V (z 3) d t x))
    (by unfold Probe; repeat' first | apply D.imp | apply D.both | apply D.every | apply D.some | apply D.iff | apply D.atom | apply D.equal | apply D.atPair | apply liftatPair | apply tOrdered | apply tIndex)
  obtain ⟨A,mA,ev⟩ := select hT exist
  refine ⟨A,mA,?_⟩
  intro j mj x
  have read : V.mem x i → (V.mem x (V.app A j) ↔ Window V F f u j x x) := ev _ mj x
  exact ⟨fun h => have mx := (V.laws.power_spec _ _).mp (sig.1 _ (mA.2 _ mj).1) _ h
                  ⟨mx,(read mx).mp h⟩,fun ⟨mx,w⟩ => (read mx).mpr w⟩

def PairChart (V : ZFCModel.{0}) (F f u i A : V.obj) :=
  ∀ j, V.mem j V.omega → ∀ x y, V.mem x i → V.mem y i →
    (V.atPair (V.app A j) x y ↔ Window V F f u j x y)

theorem select_pair_chart (exist : ∀ j, V.mem j V.omega → ∃ a, V.mem a b ∧
    ∀ x y, V.mem x i → V.mem y i → (V.atPair a x y ↔ Window V F f u j x y)) :
    ∃ A, V.Map A V.omega b ∧ PairChart V F f u i A := by
  obtain ⟨T,hT⟩ := V.relate V.omega b (push F (push f (push u (push i (V.env V.empty)))))
    (fun z => ∀ x y, V.mem x (z 5) → V.mem y (z 5) → (V.atPair (z 1) x y ↔ ∃ d s t,
      V.atPair (z 2) (z 0) (V.ordered d (V.ordered s t)) ∧
      (z 4 = z 6 → Probe V (z 3) d s x) ∧ Probe V (z 3) d t y))
    (by unfold Probe; repeat' first | apply D.imp | apply D.both | apply D.every | apply D.some | apply D.iff | apply D.atom | apply D.equal | apply D.atPair | apply liftatPair | apply tOrdered | apply tIndex)
  obtain ⟨A,mA,ev⟩ := select hT exist
  exact ⟨A,mA,ev⟩

theorem pair_chart (pr : ProdSet V.toSets i i p) (sig : Sigma V.toSets p b)
    (mA : V.Map A V.omega b) (ch : PairChart V F f u i A) :
    ∃ X Y, Chart V F f u p A X Y := by
  have points (z : V.obj) : ∃ x y, V.mem z p → V.mem x i ∧ V.mem y i ∧ z = V.ordered x y := by
    by_cases h : V.mem z p
    · obtain ⟨x,y,hx,hy,eq⟩ := (pr _).mp h
      exact ⟨x,y,fun _ => ⟨hx,hy,eq⟩⟩
    exact ⟨z,z,fun m => (h m).elim⟩
  choose X Y spec using points
  refine ⟨X,Y,?_⟩
  intro j mj z
  have read (h : V.mem z p) : V.mem z (V.app A j) ↔ Window V F f u j (X z) (Y z) := by
    obtain ⟨mx,my,eq⟩ := spec _ h
    exact (iff_of_eq (congrArg (fun t => V.mem t (V.app A j)) eq)).trans (ch _ mj _ _ mx my)
  exact ⟨fun h => have mz := (V.laws.power_spec _ _).mp (sig.1 _ (mA.2 _ mj).1) _ h
                  ⟨mz,(read mz).mp h⟩,fun ⟨mz,w⟩ => (read mz).mpr w⟩

theorem test_unique {P : V.obj → Prop} (sig : Sigma V.toSets i b)
    (ma : V.mem a b) (me : V.mem e b)
    (da : ∀ x, V.mem x i → (V.mem x a ↔ P x)) (de : ∀ x, V.mem x i → (V.mem x e ↔ P x)) :
    a = e := by
  apply V.laws.ext
  intro x
  by_cases mx : V.mem x i
  · exact (da x mx).trans (de x mx).symm
  exact iff_of_false (fun m => mx ((V.laws.power_spec _ _).mp (sig.1 _ ma) _ m))
    (fun m => mx ((V.laws.power_spec _ _).mp (sig.1 _ me) _ m))

theorem pair_unique {P : V.obj → V.obj → Prop} (pr : ProdSet V.toSets i i p)
    (sig : Sigma V.toSets p b) (ma : V.mem a b) (me : V.mem e b)
    (da : ∀ x y, V.mem x i → V.mem y i → (V.atPair a x y ↔ P x y))
    (de : ∀ x y, V.mem x i → V.mem y i → (V.atPair e x y ↔ P x y)) : a = e := by
  apply test_unique (P := fun x => V.mem x e) sig ma me _ (fun _ _ => Iff.rfl)
  intro z mz
  obtain ⟨x,y,mx,my,rfl⟩ := (pr _).mp mz
  exact (da x y mx my).trans (de x y mx my).symm

end
end IU11121.Spectra.FreshRows
