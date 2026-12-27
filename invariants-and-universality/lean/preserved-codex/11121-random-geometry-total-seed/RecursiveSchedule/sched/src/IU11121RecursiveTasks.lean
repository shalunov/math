import IU11121RecursiveClock
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

def Ample (V : ZFCModel.{0}) (w k i Y a : V.obj) :=
  ∀ h, V.AtMost h w → ∃ x, V.mem x i ∧ ¬ V.mem x h ∧
    ∀ t, V.AtMost t w → ∃ α y, V.mem α k ∧ ¬ V.mem α t ∧
      V.atPair Y α y ∧ V.atPair a x y

def Task (V : ZFCModel.{0}) (f g Y D n x a j : V.obj) :=
  (∀ z, V.atPair f z n → z = x) ∧
  ∀ u e v, V.atPair g u n → u = V.ordered e v → V.mem e D →
    j = v ∧ ∃ y, V.atPair Y a y ∧ V.atPair e x y

def Entry (V : ZFCModel.{0}) (r n x a j : V.obj) :=
  ∃ u v, V.atPair r n u ∧ u = V.ordered x v ∧ v = V.ordered a j

theorem Entry.edge (h : Entry V r n x a j) :
    V.atPair r n (V.ordered x (V.ordered a j)) := by
  obtain ⟨_,_,u,rfl,rfl⟩ := h
  exact u

theorem entry (e : V.atPair r n (V.ordered x (V.ordered a j))) :
    Entry V r n x a j := ⟨_,_,e,rfl,rfl⟩

def Slot (V : ZFCModel.{0}) (i k K J M : V.obj) :=
  ProdSet V.toSets k k K ∧ ProdSet V.toSets i K J ∧ ProdSet V.toSets k J M

def Valid (V : ZFCModel.{0}) (F f g Y D n x a j : V.obj) :=
  (∀ t, V.atPair F x t → ¬ V.mem a t) ∧ Task V f g Y D n x a j

def Compatible (V : ZFCModel.{0}) (x a j y b l : V.obj) :=
  (x = y → a = b ∧ j = l) ∧ (a = b → x = y)

def NextSlot (V : ZFCModel.{0}) (F f g Y D r n x a j : V.obj) :=
  Valid V F f g Y D n x a j ∧
  (∀ m, V.mem m n → ∃ v, V.atPair r m v) ∧
  ∀ m y b l, V.mem m n → Entry V r m y b l → Compatible V x a j y b l

def Schedule (V : ZFCModel.{0}) (F f g Y D M r : V.obj) :=
  V.sub r M ∧ (∀ n u v, V.atPair r n u → V.atPair r n v → u = v) ∧
  (∀ n x a j, Entry V r n x a j → NextSlot V F f g Y D r n x a j) ∧
  ∀ n x a j, Entry V M n x a j → NextSlot V F f g Y D r n x a j → ∃ v, V.atPair r n v

theorem schedule (V : ZFCModel.{0}) (F f g Y D M : V.obj) : ∃ r, Schedule V F f g Y D M r := by
  obtain ⟨P,hP⟩ := V.relate M (V.power M) (push F (push f (push g (push Y (V.env D)))))
    (fun z => ∃ n x a j u v, z 0 = V.ordered n u ∧ u = V.ordered x v ∧ v = V.ordered a j ∧
      NextSlot V (z 2) (z 3) (z 4) (z 5) (z 6) (z 1) n x a j)
    (by unfold NextSlot Valid Task Entry Compatible; sets16410)
  obtain ⟨r,br,mx⟩ := saturate V M P
  refine ⟨r,br.1,br.2.1,?_,fun n x a j h nv => mx _ _ h.edge
    ⟨r,fun _ m => m,(rel_all hP _ _).mpr ⟨h.edge,(V.laws.power_spec _ _).mpr br.1,
      n,x,a,j,_,_,rfl,rfl,rfl,nv⟩⟩⟩
  intro n x a j h
  obtain ⟨t,sub,z⟩ := br.row h.edge
  obtain ⟨_,_,m,y,b,l,_,_,eq,rfl,rfl,ok,prev,comp⟩ := (rel_all hP _ _).mp z
  obtain ⟨rfl,e⟩ := ordered_inj (M := V) eq
  obtain ⟨rfl,e2⟩ := ordered_inj (M := V) e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e2
  refine ⟨ok,?_,?_⟩
  · intro m hm
    obtain ⟨v,mv⟩ := prev _ hm
    exact ⟨v,sub _ mv⟩
  intro m y b l hm e
  obtain ⟨v,mv⟩ := prev _ hm
  obtain rfl := br.2.1 _ _ _ (sub _ mv) e.edge
  exact comp _ _ _ _ hm (entry mv)

end
end IU11121.Spectra.Recursive
