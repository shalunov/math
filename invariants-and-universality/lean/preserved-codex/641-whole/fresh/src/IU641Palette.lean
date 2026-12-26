import IU641Rings

/-! The stage z = ⟨k,⟨⟨t,o⟩,d⟩⟩ handles test t at the shared head k.
Its single control bit is read from row k and column ⟨t,o⟩ + d.
The two orientations use o = 0 and o = 1. -/
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open InvariantsUniversality.Chapter6
namespace Bands
variable {k n b i j l w z : N M}

variable {R B F x y : M.obj}

def param (z : N M) := lo (hi z)
def col (z : N M) := plus (param z) (hi (hi z))
def startAt (b : N M) := S (cp (S (ev b)) b)
def block (R : M.obj) (z b : N M) :=
  band (arr M R (lo z)) (lo (param z)) (startAt b)
def step (R : M.obj) (z b : N M) :=
  S (plus b (plus (lo z) (lo (block R z b))))

def side (x : M.obj) (z : N M) : N M :=
  if digit M x (lo z) (col z) ↔ hi (param z) = 0 then 0 else 1

def pattern (R B x : M.obj) (z i j : N M) :=
  if i = lo z ∧ j = val M B z then digit M x (lo z) (col z)
  else look (block R z (val M B z)) (cp (slot (lo z) (side x z) i) j) ≠ 0

theorem row_le (z : N M) : lo z ≤ z := by
  obtain ⟨i,j,rfl⟩ := cp_onto z
  rw [lo_cp]; exact cpL _ _

theorem col_bound (z : N M) : z ≤ cp (lo z) (cp (col z) (col z)) := by
  have b := InternalJ.cp_mono (refl (lo z))
    (InternalJ.cp_mono (leP (param z) (hi (hi z))) (leQ (param z) (hi (hi z))))
  unfold param at b
  rw [cp_inv,cp_inv] at b
  exact b

theorem blockN (R : M.obj) {z b : Γ → N M} (hz : Num A z) (hb : Num A b) :
    Num A (fun a => block R (z a) (b a)) := by
  unfold block arr startAt ev param
  apply bandN <;> fd

theorem sideN {x : Γ → M.obj} {z : Γ → N M} (hx : V A x) (hz : Num A z) :
    Num A (fun a => side (x a) (z a)) := by
  unfold side digit col param
  apply Num.cond <;> fd

theorem patternD (R B : M.obj) {x : Γ → M.obj} {z i j : Γ → N M}
    (hx : V A x) (hz : Num A z) (hi : Num A i) (hj : Num A j) :
    D A (fun a => pattern R B (x a) (z a) (i a) (j a)) := by
  unfold pattern
  have ite_prop (p q r : Prop) [Decidable p] :
      (if p then q else r) = ((p ∧ q) ∨ (¬p ∧ r)) := by
    by_cases h : p <;> simp [h]
  simp only [ite_prop]
  unfold digit col param slot ev
  repeat' first | with_reducible apply blockN | with_reducible apply sideN |
    with_reducible apply Num.look | with_reducible apply Num.cut | fo2

structure Reader (M : Model.{u}) (R B F : M.obj)  : Prop extends Radii M B where
  advance : ∀ z, val M B (S z) = step R z (val M B z)
  graph : GraphOn M F (grid M) (grid M)
  bit : ∀ x, M.mem x (grid M) → ∀ z i j, Ring B z i j →
    (digit M (read M F x) i j ↔ pattern R B x z i j)

theorem build (M : Model.{u}) (R : M.obj) : ∃ B F, Reader M R B F := by
  have s : Step (step (M:=M) R) := by
    intro Δ C a b ha hb
    exact (hb.add (ha.lo.add (blockN R ha hb).lo)).s
  obtain ⟨B,h,e⟩ := radii s (fun _ _ => ltS.mpr (leP _ _))
  obtain ⟨F,g,u⟩ := paint h (p:=pattern R B) (fun a b c d => patternD R B a b c d)
  exact ⟨B,F,h,e,g,u⟩

theorem Reader.record (r : Reader M R B F) (hx : M.mem x (grid M)) (z : N M) :
    digit M (read M F x) (lo z) (val M B z) ↔ digit M x (lo z) (col z) := by
  rw [r.bit x hx z _ _ ⟨.inr (refl _),llt (ll (row_le z) (r.large z)) (r.grow z),r.grow z⟩,
    pattern,ite_eq_left ⟨rfl,rfl⟩]

theorem Reader.reflect (r : Reader M R B F) (hx : M.mem x (grid M)) (hy : M.mem y (grid M))
    (k : N M) (e : E0 M (read M (read M F x) k.v) (read M (read M F y) k.v)) :
    E0 M (read M x k.v) (read M y k.v) := by
  obtain ⟨b,h⟩ := e
  refine ⟨b,?_⟩
  intro n hn
  let z := cp k (cp 0 n)
  have hk : lo z = k := lo_cp _ _
  have hc : col z = n := by rw [col,param,show hi z = cp 0 n from hi_cp _ _,lo_cp,hi_cp,zp]
  have u := r.record hx z
  have v := r.record hy z
  rw [hk,hc] at u v
  exact u.symm.trans ((h _ (ll hn (ll (ll (cpR 0 n) (cpR k _)) (r.large z)))).trans v)

end Bands
end IU641.FO
