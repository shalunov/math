import IU821Compact

noncomputable section
namespace IU821Internal
open Set Function Filter MeasureTheory Topology TopologicalSpace
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology BigOperators

/-! Concrete decoders for the tree to be reflected. Decoding uses only
finite recursion and the square-shell pairing. The choice of a listing
for encoding a finite set is used only for external surjectivity. -/

def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, k => k.unpair.1 :: unpack n k.unpair.2

def pack : List ℕ → ℕ
  | [] => 0
  | a :: t => Nat.pair a (pack t)

def readList (n : ℕ) : List ℕ := unpack n.unpair.1 n.unpair.2

def storeList (l : List ℕ) : ℕ := Nat.pair l.length (pack l)

theorem read_store (l : List ℕ) : readList (storeList l) = l := by
  simp only [readList,storeList,Nat.unpair_pair]
  induction l with
  | nil => rfl
  | cons x xs ih => simp [unpack,pack,ih]

def readWord (n : ℕ) : Word := (readList n).map (fun k => k == 1)
def storeWord (w : Word) := storeList (w.map Bool.toNat)

theorem word_roundtrip (w : Word) : readWord (storeWord w) = w := by
  rw [readWord,storeWord,read_store,List.map_map]
  have e : (fun k : ℕ => k == 1) ∘ Bool.toNat = id := by funext b; cases b <;> rfl
  rw [e,List.map_id]

def readBan (n : ℕ) : ClopenCode := ((readList n).map readWord).toFinset
def storeBan (b : ClopenCode) : ℕ := storeList (b.toList.map storeWord)

theorem ban_roundtrip (b : ClopenCode) : readBan (storeBan b) = b := by
  rw [readBan,storeBan,read_store,List.map_map]
  simp [Function.comp_def,word_roundtrip]

def loadNode : (m : ℕ) → ℕ → (Fin m → Bool) → ℕ
  | 0, k, _ => k
  | m+1, k, x => loadNode m (if x 0 then k.unpair.2 else k.unpair.1) (Fin.tail x)

def saveNode : (m : ℕ) → ((Fin m → Bool) → ℕ) → ℕ
  | 0, f => f (fun _ => false)
  | m+1, f => Nat.pair (saveNode m (fun x => f (Fin.cons false x)))
      (saveNode m (fun x => f (Fin.cons true x)))

theorem node_roundtrip (m : ℕ) (f : (Fin m → Bool) → ℕ) :
    loadNode m (saveNode m f) = f := by
  induction m with
  | zero =>
    funext x
    exact congrArg f (Subsingleton.elim _ _)
  | succ m ih =>
    funext x
    rw [loadNode,saveNode,Nat.unpair_pair]
    have e := Fin.cons_self_tail x
    split
    · rename_i h
      rw [ih,← h,e]
    · rename_i h
      rw [ih,← Bool.eq_false_iff.mpr h,e]

def getTable (k : ℕ) : Lookup := ⟨k.unpair.1,loadNode k.unpair.1 k.unpair.2⟩
def saveTable (v : Lookup) : ℕ := Nat.pair v.1 (saveNode v.1 v.2)

theorem table_roundtrip (t : Lookup) : getTable (saveTable t) = t := by
  rw [getTable,saveTable,Nat.unpair_pair]; simp [node_roundtrip]

def recode (t : Lookup) : Lookup := ⟨t.1,fun x => storeBan (enumBanCode (t.2 x))⟩

theorem recode_read (t : Lookup) (x : Tape) :
    readBan (Lookup.read (getTable (saveTable (recode t))) x) = enumBanCode (Lookup.read t x) := by
  rw [table_roundtrip]
  exact ban_roundtrip _

end IU821Internal

