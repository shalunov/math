import IU1077CapIndex
set_option autoImplicit false
namespace IU1077.Cap
abbrev Coord := ℕ × ℕ × ℕ
def normMul (a b : Coord) : Coord :=
  ((a.1 + b.1 + a.2.2 * b.2.1)%7,(a.2.1+b.2.1)%7,(a.2.2+b.2.2)%7)
def key (i : Coord) := 49*i.1+7*i.2.1+i.2.2
def cmp (i j : Coord) := decide (key i ≤ key j)
def powCoord (g : Coord) : ℕ → Coord
  | 0 => (0,0,0)
  | n+1 => normMul g (powCoord g n)

def refls : List ℕ := [0,1,17,39,41,44,48,54,62]
def lines : List Coord :=
  [(1,1,2),(4,1,1),(5,1,3),(0,0,1),(0,1,0),(1,0,0),(6,1,5),(3,1,6),(2,1,4)]
def vertices := (List.range 7).flatMap fun i =>
  (List.range 7).flatMap fun j => (List.range 7).map fun k => (i,j,k)
def spokes := lines.flatMap fun g => (List.range 7).map (powCoord g)
def cross {α β γ : Type} (f : α → β → γ) (a : List α) (b : List β) :=
  a.flatMap fun i => b.map (f i)
def copies {α : Type} (n : ℕ) (a : List α) := (List.replicate n a).flatten
def radix {α : Type} (key : α → ℕ) : ℕ → List α → List α
  | 0,l => l
  | n+1,l => radix key n (l.filter fun x => (key x).testBit n) ++
      radix key n (l.filter fun x => !(key x).testBit n)
theorem radix_perm {α : Type} (f : α → ℕ) (n : ℕ) (l : List α) :
    (radix f n l).Perm l := by
  induction n generalizing l with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    rw [radix]
    exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)
theorem by_sort {α : Type} {a b : List α} (f : α → ℕ) (n : ℕ)
    (he : radix f n a = radix f n b) : List.Perm a b := by
  have ha := radix_perm f n a
  rw [he] at ha
  exact ha.symm.trans (radix_perm f n b)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem diff_table : List.Perm (cross (fun i j => (72*i+j)%73) refls refls)
    (List.replicate 8 0 ++ List.range 73) := by
  apply by_sort id 7
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem quad_table : List.Perm (cross normMul spokes spokes)
    (copies 14 spokes ++ copies 9 vertices) := by
  apply by_sort key 9
  decide +kernel
end IU1077.Cap
