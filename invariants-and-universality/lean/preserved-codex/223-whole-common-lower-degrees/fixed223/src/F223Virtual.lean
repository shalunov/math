import IU222SignedReadout
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding
open IU225.PackedProgram IU225.FiniteCert
variable {o p q u v' : Fn M} {B L R Q a₀ c v₀ h N₀ l s t₀ : N M}

/-- Numerical checks with a virtual oracle whose word is an argument.
A malformed word is also total. -/
theorem virtual_rule {r w k i y u : Fn M} (hp : Computes o p)
    (hr : Computes o r) (hw : Computes o w) (hk : Computes o k)
    (hi : Computes o i) (hy : Computes o y) (hu : Computes o u) :
    Tests o (fun x => Rule (fun j => bool (look (p x) j)) (r x) (w x) (k x)
      (i x) (y x) (u x)) := by
  have ro := (hp.look hi).bool
  unfold Rule
  cs

theorem virtual_checks {w i y : Fn M} (hp : Computes o p) (hc : Computes o q)
    (hi : Computes o i) (hy : Computes o y) (hw : Computes o w) :
    Tests o (fun x => Checks (fun j => bool (look (p x) j)) (q x)
      (i x) (y x) (w x)) := by
  unfold Checks outputOf lengthOf
  apply Tests.and
  · cs
  apply Tests.and
  · cs
  unfold Valid
  apply Tests.allBelow
  · apply Tests.imp
    · cs
    apply Tests.and
    · unfold lengthOf; cs
    apply virtual_rule <;> cs
  · cs

theorem virtual_read (a : Computes o p) (t : Computes o q) (b : Computes o u) :
    Computes o (fun i => bit (join (unword (p i)) (tag (q i))) (u i)) := by
  have d := (compDiv o).ap b
  apply (d.right.ifz (a.look d.left).bool
    (d.left.iflt t (Computes.kon 1) (Computes.kon 0))).cong
  intro j
  rcases parity (u j) with ⟨i,e|e⟩
  · simp only [e,div_even,hi_cp,lo_cp,ite_true]
    have h : Inside (fun i => look (p j) i) := graph_exists (by fw)
    exact (h.bit_tape i).symm.trans (join_spec _ _ i).1.symm
  simp only [e,div_odd,hi_cp,lo_cp,ite_eq_right nz]
  exact (tag_bit _ _).symm.trans (join_spec _ _ i).2.symm

/-- The parent packet stores a numerical ticket and a word on the raw
representative. The unique label is zero. -/
def issue (B a p : N M) := dispatch (unword (hi p)) (command B 0 a (lo p))
def width (B a : N M) := lo (look B (cp 0 a))

theorem virtual_dispatch (B : N M) (ha : Computes o p) (ht : Computes o q) :
    Computes o (fun i => issue B (p i) (q i)) := by
  have v := (Computes.kon B).look ((Computes.kon 0).pair ha)
  simp only [issue,dispatch,command,lo_cp,hi_cp,Lookup,Cyl]
  apply v.right.look
  apply Computes.tab v.left
  exact virtual_read (ht.right.ap Computes.ident.left) (ht.left.ap Computes.ident.left)
    Computes.ident.right

theorem issue_eq {r : Real M} (e : InCyl r (hi s)) (l : width B a₀ ≤ lo (hi s)) :
    issue B a₀ s = dispatch r (command B 0 a₀ (lo s)) := by
  simp only [issue,dispatch,command,lo_cp,hi_cp,Lookup]
  apply congrArg (look _)
  apply cyl_eq
  intro z hz
  rcases parity z with ⟨i,rfl|rfl⟩
  · unfold ev at *
    rw [(join_spec _ _ _).1,(join_spec _ _ _).1]
    have j := tll (llt (leP _ _) hz) l
    exact ((unword_cyl _) i j).trans (e i j).symm
  unfold ev
  rw [(join_spec _ _ _).2,(join_spec _ _ _).2]

theorem test_exists {p : N M → N M → Prop}
    (hp : Tests o (fun x => p (lo x) (hi x))) (hb : Computes o q) :
    Tests o (fun i => ∃ j, j < q i ∧ p i j) := by
  apply (Tests.allBelow (p:=fun i j => ¬p i j) hp.not hb).not.congr
  intro i
  exact ⟨fun h => byContradiction (fun a => h (fun j l t => a ⟨j,l,t⟩)),
    fun ⟨j,l,t⟩ h => h j l t⟩

theorem lift_left (hf : Computes o p) : Computes o (fun x => p (lo x)) :=
  hf.ap Computes.ident.left

theorem shift2 (hf : Computes o p) : Computes o (fun x => p (lo (lo x))) :=
  hf.ap Computes.ident.left.left

theorem shift3 (hf : Computes o p) : Computes o (fun x => p (lo (lo (lo x)))) :=
  hf.ap Computes.ident.left.left.left

theorem shift4 (hf : Computes o p) : Computes o (fun x => p (lo (lo (lo (lo x))))) :=
  hf.ap Computes.ident.left.left.left.left

theorem shift5 (hf : Computes o p) : Computes o (fun x => p (lo (lo (lo (lo (lo x)))))) :=
  hf.ap Computes.ident.left.left.left.left.left

theorem shift6 (hf : Computes o p) : Computes o (fun x => p (lo (lo (lo (lo (lo (lo x))))))) :=
  hf.ap Computes.ident.left.left.left.left.left.left

macro "vt223" : tactic => `(tactic| repeat' first
  | assumption | with_reducible apply Tests.and | with_reducible apply Tests.or
  | with_reducible apply Tests.imp | with_reducible apply Tests.not
  | with_reducible apply Tests.lt | with_reducible apply Tests.eq
  | with_reducible apply Tests.le | with_reducible apply Tests.allBelow
  | with_reducible apply test_exists | with_reducible apply virtual_checks
  | with_reducible apply virtual_dispatch
  | with_reducible apply Computes.look | with_reducible apply Computes.ifz
  | with_reducible apply Computes.bx | with_reducible apply Computes.bool
  | with_reducible apply Computes.kon | with_reducible apply Computes.pair
  | with_reducible apply Computes.succ | with_reducible apply Computes.prev
  | with_reducible apply shift6
  | with_reducible apply shift5
  | with_reducible apply shift4
  | with_reducible apply shift3
  | with_reducible apply shift2
  | with_reducible apply lift_left
  | with_reducible apply Computes.left | with_reducible apply Computes.right
  | with_reducible apply Computes.ident)

def Link (B L a p q : N M) :=
  width B a ≤ lo (hi p) ∧ hi (lo (issue B a p)) = lo q ∧
  ∀ i, i < lo (hi q) → ∃ w, w < L ∧ lo w ≤ lo (hi p) ∧
    Checks (fun j => bool (look (hi p) j)) (hi (issue B a p)) i (bool (look (hi q) i)) w

theorem link_test {a : Fn M} (B : N M) (hl : Computes o u) (ha : Computes o a)
    (hp : Computes o p) (hq : Computes o q) :
    Tests o (fun i => Link B (u i) (a i) (p i) (q i)) := by
  unfold Link width
  vt223

end IU223FO.Fixed
