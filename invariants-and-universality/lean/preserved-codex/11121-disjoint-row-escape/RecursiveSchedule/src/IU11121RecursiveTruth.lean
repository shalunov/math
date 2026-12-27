import IU11121RecursiveHull
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

/-- All nonempty sets of nodes have a member using no node in the set.
The sets, nodes and dependency edges are internal. -/
def Ranked (V : ZFCModel.{0}) (C : V.obj) :=
  ∀ H, V.sub H V.omega → (∃ n, V.mem n H) →
    ∃ n, V.mem n H ∧ ∀ m, V.atPair C n m → ¬ V.mem m H

def Row (V : ZFCModel.{0}) (A n t : V.obj) := ∀ q, V.atPair A n q ↔ V.mem q t

def Rays (V : ZFCModel.{0}) (i A : V.obj) :=
  ∀ n, V.mem n V.omega → ∃ t, (t = V.empty ∨ V.mem t i) ∧ Row V A n t

def Program (V : ZFCModel.{0}) (i Q U A B C : V.obj) :=
  V.sub A U ∧ V.sub B U ∧ V.sub C Q ∧ Rays V i A ∧ Rays V i B ∧ Ranked V C

def Below (V : ZFCModel.{0}) (A n x : V.obj) := ∃ q, V.atPair A n q ∧ ¬ V.mem q x
def Seen (V : ZFCModel.{0}) (C n v : V.obj) := ∃ m, V.atPair C n m ∧ V.mem m v

def Truth (V : ZFCModel.{0}) (A B C x y v : V.obj) :=
  V.sub v V.omega ∧ ∀ n, V.mem n V.omega →
    (V.mem n v ↔ ¬ (Below V A n x ∨ Below V B n y ∨ Seen V C n v))

def Decodes (V : ZFCModel.{0}) (i A B C n a : V.obj) :=
  ∀ x y, V.mem x i → V.mem y i →
    ∃ v, Truth V A B C x y v ∧ (V.mem n v ↔ V.atPair a x y)

theorem Ranked.unique (rank : Ranked V C) (hv : Truth V A B C x y v)
    (hw : Truth V A B C x y w) : v = w := by
  obtain ⟨H,hH⟩ := V.cut V.omega (push v (V.env w))
    (fun z => ¬ (V.mem (z 0) (z 1) ↔ V.mem (z 0) (z 2))) (by sets16410)
  apply V.laws.ext
  intro u
  by_cases hu : V.mem u V.omega
  · by_contra bad
    obtain ⟨n,hn,mn⟩ := rank H (fun _ m => ((hH _).mp m).1) ⟨_,(hH _).mpr ⟨hu,bad⟩⟩
    obtain ⟨no,diff⟩ := (hH n).mp hn
    apply diff
    change V.mem n v ↔ V.mem n w
    have read : Seen V C n v ↔ Seen V C n w := by
      refine exists_congr fun m => and_congr_right fun e => ?_
      by_cases hm : V.mem m V.omega
      · by_contra h
        exact mn m e ((hH _).mpr ⟨hm,h⟩)
      exact iff_of_false (mt (hv.1 _) hm) (mt (hw.1 _) hm)
    rw [hv.2 _ no,hw.2 _ no,read]
  exact iff_of_false (mt (hv.1 _) hu) (mt (hw.1 _) hu)

def Arrows (V : ZFCModel.{0}) (r f C : V.obj) :=
  ∀ n m, V.atPair C n m ↔
    ∃ a k e, V.atPair f a n ∧ V.atPair r a k ∧ V.mem e k ∧ V.atPair f e m

def Labels (V : ZFCModel.{0}) (i f A : V.obj) (left : Bool) :=
  ∀ n q, V.atPair A n q ↔
    ∃ a t, V.atPair f a n ∧ V.mem t i ∧ V.mem q t ∧ Leaf V i a t left

theorem same_node (mf : V.Map f s V.omega) (inj : V.InjOn f s)
    (ea : V.atPair f a n) (eb : V.atPair f b n) : a = b :=
  inj a b (pair_domain mf ea).1 (pair_domain mf eb).1 ((map_at mf ea).trans (map_at mf eb).symm)

theorem leaf_eq {left : Bool} (ht : V.mem t i)
    (hu : V.mem u i) (l : Leaf V i a t left) (m : Leaf V i a u left) : t = u := by
  have agree (z) (hz : V.mem z i) : Lower V t z ↔ Lower V u z := by
    have h := not_iff_not.mp ((l z z hz hz).symm.trans (m z z hz hz))
    simpa only [ite_self] using h
  apply sub_eq (V := V)
  · intro q h
    by_contra no
    obtain ⟨_,m,n⟩ := (agree u hu).mp ⟨q,h,no⟩
    exact n m
  intro q h
  by_contra no
  obtain ⟨_,m,n⟩ := (agree t ht).mpr ⟨q,h,no⟩
  exact n m

end
end IU11121.Spectra.Recursive
