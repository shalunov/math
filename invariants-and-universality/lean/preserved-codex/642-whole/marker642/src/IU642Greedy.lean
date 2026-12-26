import IU642Interval

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}


def tri (a b c : N M) := cp a (cp b c)
def vote (x : Real M) (n a b c : N M) : N M :=
  if den n*a ≤ codeNum x n * (a+b+c) then if b ≤ c then 2 else 1 else 0
def incDist (n k j a : N M) := a * S n + if j = k then 0 else fac n
def tick (x : Real M) (n w : N M) : N M :=
  let a := lo w
  let b := lo (hi w)
  let c := hi (hi w)
  let j := vote x n a b c
  tri (incDist n 0 j a) (incDist n 1 j b) (incDist n 2 j c)
def ledger (x : Real M) := iter (tri 0 0 0) (tick x)
def sel (x : Real M) (n : N M) :=
  let w := ledger x n
  vote x n (lo w) (lo (hi w)) (hi (hi w))
def flag (x : Real M) (k n : N M) : N M := if sel x n = k then 1 else 0
def player (x : Real M) (k : N M) := tape (flag x k)

theorem dvote (x : Real M) {p : Γ → N M} (n : Num A i) (a : Num A j)
    (b : Num A k) (c : Num A p) : Num A (fun z => vote x (i z) (j z) (k z) (p z)) :=
  Num.cond ((dprod (denDef n) a).le (dprod (codeDef (RV.const x) n) ((a.add b).add c)))
    (Num.cond (b.le c) (Num.const _) (Num.const _)) (Num.const _)
theorem dincDist (l : N M) (n : Num A i) (a : Num A j) (b : Num A k) :
    Num A (fun z => incDist (i z) l (j z) (k z)) :=
  (dprod b n.s).add (Num.cond (a.eq (Num.const l)) (Num.const _) (dfac n))
theorem tickStep (x : Real M) : Step (tick x) := by
  intro _ _ _ _ n w
  have d := dvote x n w.lo w.hi.lo w.hi.hi
  exact (dincDist 0 n d w.lo).cp ((dincDist 1 n d w.hi.lo).cp (dincDist 2 n d w.hi.hi))

theorem ledgerDef (x : Real M) (h : Num A i) : Num A (fun z => ledger x (i z)) :=
  Num.iter (s:=fun _ => tick x) (Num.const _) h
    (tickStep x (Num.norm (V.last _).up) (Num.norm (V.last _)))
theorem playerBit (x : Real M) (k n : N M) : bit (player x k) n = flag x k n := by
  have a := Num.norm (V.root M)
  have w := ledgerDef x a
  have d : Inside (flag x k) := graph_exists
    (Num.cond ((dvote x a w.lo w.hi.lo w.hi.hi).eq (Num.const k)) (Num.const _) (Num.const _))
  rw [player,d.bit_tape]; unfold flag; split <;> simp [bool]

def traceAt (x y z : Real M) (n : N M) := tri (num y z n) (num x z n) (num x y n)
def weightSum (x y z : Real M) := num y z ⊹ num x z ⊹ num x y
theorem tickCorrect (r : Real M) (n : N M)
    (ih : ledger r n = traceAt (player r 0) (player r 1) (player r 2) n) :
    let x := player r 0
    let y := player r 1
    let z := player r 2
    ledger r (S n) = traceAt x y z (S n) ∧
    ((den n * num y z n ≤ codeNum r n * weightSum x y z n ∧ delta y z n = fac n ∧
      ((num x z n ≤ num x y n ∧ delta x z n = fac n ∧ delta x y n = 0) ∨
       (num x y n ≤ num x z n ∧ delta x z n = 0 ∧ delta x y n = fac n))) ∨
    (codeNum r n * weightSum x y z n ≤ den n * num y z n ∧
      delta y z n = 0 ∧ delta x z n = fac n ∧ delta x y n = fac n)) := by
  have v1 : (2:N M) ≠ 1 := by rw [twoDef,addOne]; exact ne_of_gt (next _)
  have v0 : (2:N M) ≠ 0 := by rw [twoDef,addOne]; exact sn _
  have h : ledger r (S n) = tick r n (ledger r n) := iter_succ _ (tickStep r) n
  simp only [h,tick,traceAt,weightSum,more,incDist,numStep,delta,playerBit,flag,sel,ih,
    tri,lo_cp,hi_cp,vote]
  split
  · split
    · simp_all
    · rename_i _ t
      have g := le_of_not_ge t
      simp_all
  · rename_i t
    have g := le_of_not_ge t
    simp_all

theorem ledgerCorrect (r : Real M) (n : N M) :
    ledger r n = traceAt (player r 0) (player r 1) (player r 2) n := by
  apply D.ind (r:=fun i => ledger r i = traceAt (player r 0) (player r 1) (player r 2) i) _ _ _ n
  · unfold traceAt tri
    repeat' first | with_reducible apply ledgerDef | with_reducible apply dnum | fo7
  · rw [ledger,iter_zero _ (tickStep r),traceAt,num0,num0,num0]
  exact fun j h => (tickCorrect r j h).1

def Moves (r x y z : Real M) := ∀ n : N M,
  ((den n * num y z n ≤ codeNum r n * weightSum x y z n ∧ delta y z n = fac n ∧
    ((num x z n ≤ num x y n ∧ delta x z n = fac n ∧ delta x y n = 0) ∨
     (num x y n ≤ num x z n ∧ delta x z n = 0 ∧ delta x y n = fac n))) ∨
  (codeNum r n * weightSum x y z n ≤ den n * num y z n ∧
    delta y z n = 0 ∧ delta x z n = fac n ∧ delta x y n = fac n))
theorem allMoves (r : Real M) : Moves r (player r 0) (player r 1) (player r 2) :=
  fun n => (tickCorrect r n (ledgerCorrect r n)).2

variable {r x y z : Real M}

theorem Moves.growth (h : Moves r x y z) (n : N M) :
    weightSum x y z (S n) = weightSum x y z n * S n + 2 * fac n := by
  simp only [weightSum,more,numStep]
  rcases h n with ⟨_,e,(⟨_,f,g⟩|⟨_,f,g⟩)⟩|⟨_,e,f,g⟩ <;> rw [e,f,g] <;> ring

theorem Moves.large (h : Moves r x y z) : Large (weightSum x y z) := by
  apply (massLarge.mpr (diff_far (b:=(0:N M)) (fun i _ => bitsApart i))).up
  apply bdd_of
  intro n
  apply D.ind (r:=fun i => num (blank M) (fullTape M) i ≤ weightSum x y z i) _ _ _ n
  · unfold weightSum more; mdef
  · rw [num0]; exact zle _
  intro i ih
  rw [h.growth,numStep,delta,ite_eq_right (bitsApart _),two_mul]
  exact add_le_add (mulMono ih _) (leP _ _)

theorem Moves.balanced (h : Moves r x y z) :
    num x z ≼ₕ num x y ∧ num x y ≼ₕ num x z := by
  have aux (n : N M) : num x z n ≤ num x y n + fac n ∧ num x y n ≤ num x z n + fac n := by
    apply D.ind (r:=fun i => num x z i ≤ num x y i + fac i ∧ num x y i ≤ num x z i + fac i) _ _ _ n
    · mdef
    · rw [num0,num0]; exact ⟨zle _,zle _⟩
    intro i ih
    rw [numStep,numStep,facS]
    have b : fac i ≤ fac i * S i := by
      rw [← addOne,mul_add,mul_one]; exact leQ _ _
    have a := mulMono ih.1 (S i)
    have c := mulMono ih.2 (S i)
    simp only [mulDef,add_mul] at a c
    rcases h i with ⟨_,_,(⟨k,f,g⟩|⟨k,f,g⟩)⟩|⟨_,_,f,g⟩
    · rw [f,g,add_zero]
      exact ⟨add_le_add (mulMono k _) b,ll c (monoL _ (leP _ _))⟩
    · rw [f,g,add_zero]
      exact ⟨ll a (monoL _ (leP _ _)),add_le_add (mulMono k _) b⟩
    rw [f,g,add_right_comm (_*S i) (fac i),add_right_comm (num x z i * S i) (fac i)]
    exact ⟨monoL _ a,monoL _ c⟩
  exact ⟨⟨1,fun n => by rw [one_mul];exact (aux n).1⟩,⟨1,fun n => by rw [one_mul];exact (aux n).2⟩⟩
end IU823FO.CM642
