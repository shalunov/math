import IU222MajorityLists
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


open IU225.PackedProgram IU225.FiniteCert
set_option maxHeartbeats 16000000
variable {o : Fn M} {G : M.obj} {U : N M → Real M → N M} {r s : Real M}
    {B a z y c i j l b v : N M}

def Vote (B l c p z : N M) :=
  ∃ t, t < c ∧ DistinctVotes l t ∧ ∀ i, i < S l →
    ∃ y, y < c ∧ look p y = 0 ∧
      PacketHop B (look t i) c (lo z) (lo y) ∧ PacketHop B (look t i) c (hi z) (hi y)

theorem vote_test (B l : N M) {c p z : Fn M} (d : Computes o c)
    (g : Computes o p) (h : Computes o z) : Tests o (fun t => Vote B l (c t) (p t) (z t)) := by
  unfold Vote
  apply tests_exists _ d
  apply Tests.and (votes_test l Computes.ident.right)
  apply Tests.allBelow _ (Computes.kon _)
  apply tests_exists _ (d.ap Computes.ident.left.left)
  let i := Computes.ident.left (o:=o)
  have t := i.left.right.look i.right
  have b := d.ap i.left.left
  have m := h.ap i.left.left
  exact (Tests.zero ((g.ap i.left.left).look Computes.ident.right)).and
    ((hop_test (Computes.kon _) t b m.left Computes.ident.right.left).and
    (hop_test (Computes.kon _) t b m.right Computes.ident.right.right))

def answer (z : N M) := bx (lo (hi (lo (lo z)))) (lo (hi (lo (hi z))))
def firstVotes (c v : N M) := tab c (fun z => if answer z = v then 0 else 1)
def nextVotes (B l c p : N M) := tab c (fun z => if Vote B l c p z then 0 else 1)
def votesAt (B l c v n : N M) :=
  iter (firstVotes c v) (fun _ => nextVotes B l c) n

theorem first_comp {c v : Fn M} (h : Computes o c) (t : Computes o v) :
    Computes o (fun i => firstVotes (c i) (v i)) :=
  Computes.tab (r:=fun i z => if answer z = v i then 0 else 1) h
    (Tests.eq (Computes.ident.right.left.left.right.left.bx
      Computes.ident.right.right.left.right.left) (t.ap Computes.ident.left))

theorem next_comp (B l : N M) {c p : Fn M} (h : Computes o c) (t : Computes o p) :
    Computes o (fun i => nextVotes B l (c i) (p i)) :=
  Computes.tab (r:=fun i z => if Vote B l (c i) (p i) z then 0 else 1) h
    (vote_test B l (h.ap Computes.ident.left) (t.ap Computes.ident.left) Computes.ident.right)

theorem votes_comp (B l : N M) {c v n : Fn M} (h : Computes o c) (t : Computes o v)
    (w : Computes o n) : Computes o (fun i => votesAt B l (c i) (v i) (n i)) :=
  Computes.loop (s:=fun i _ => nextVotes B l (c i)) w (first_comp h t)
    (next_comp B l (h.ap Computes.ident.left) Computes.ident.right.right)

theorem votes_step (B l c : N M) : Step (fun _ => nextVotes B l c) :=
  fun _ j => (FnV.fixed (next_comp (o:=fun _ => 0) B l (Computes.kon c) Computes.ident).1).call j

theorem votes_zero (B l c v z : N M) (h : z < c) :
    look (votesAt B l c v 0) z = 0 ↔ answer z = v := by
  have w : Inside (fun z => if answer z = v then 0 else 1) :=
    (Tests.eq (Computes.ident.left.left.right.left.bx
      Computes.ident.right.left.right.left) (Computes.kon v) (o:=fun _ => 0)).1
  rw [votesAt,iter_zero _ (votes_step _ _ _),firstVotes,look_tab w h]
  split <;> simp [*,nz]

theorem votes_s (B l c v n z : N M) (h : z < c) :
    look (votesAt B l c v (S n)) z = 0 ↔ Vote B l c (votesAt B l c v n) z := by
  have w : Inside (fun z => if Vote B l c (votesAt B l c v n) z then 0 else 1) :=
    (vote_test (o:=fun _ => 0) B l (Computes.kon c) (Computes.kon _) Computes.ident).1
  unfold votesAt at w ⊢
  rw [iter_succ _ (votes_step _ _ _),nextVotes,look_tab w h]
  split <;> simp [*,nz]

end IU222FO.Decode
