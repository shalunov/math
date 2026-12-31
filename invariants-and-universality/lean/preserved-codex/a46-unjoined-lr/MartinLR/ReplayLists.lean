import MartinLR.PriceCode
import MartinLR.Grid.Scheduler
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Replay
open Classical Computes Hyp
open MartinLR.Grid.Schedule.Replay (Catalogue)
open MartinLR.Grid.Schedule.Replay
open FirstJump.Minima.Internal (RandomMinimum)
universe u
variable {M : Model.{u}} {w x y z r s t m P K : Real M} {i j k l d n e g : N M}
variable {Γ : Type u} {A : Ctx M Γ} {X Y Z : Γ → Real M} {I J : Γ → N M}
variable {F : Real M → M.obj} {f h : Fn M}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
open MartinLR.Grid.Schedule.Walk (contains)
open Weighted (Catalog)
variable {o b c : Fn M} {B : Catalog w}

def original (i : N M) := cp (lo (lo (hi i))) (cp (hi (lo (hi i))) (lo i))
def bound (B : Catalog w) (i : N M) := B.support (original i)
def roster (B : Catalog w) (i : N M) := IU823FO.tab (bound B i) id

def pieceBit (a t i : N M) :=
  if lo i = 0 then IU823FO.look a (hi i)
  else IU823FO.look t (cp (pred (lo i)) (hi i))

def decision (B : Catalog w) (i : N M) :=
  let z := lo i
  let T := Weighted.fullTable B (original z) (hi (hi z))
  let q := hi i
  let L := IU823FO.tab (bound B z) (pieceBit (lo q) (lo (hi q)))
  IU823FO.look (IU823FO.look (hi T) L) (hi (hi q))

theorem original_pc (a : Computes o f) :
    Computes o (fun i => original (f i)) :=
  a.right.left.left.pair (a.right.left.right.pair a.left)

theorem bound_pc (B : Catalog w) : Computes (bit w) (bound B) :=
  B.supportPC.ap (original_pc ident)

theorem roster_pc (B : Catalog w) : Computes (bit w) (roster B) :=
  Computes.tab (r:=fun _ => id) (bound_pc B) ident.right

theorem piece_pc (a : Computes o f) (b : Computes o h) (v : Computes o c) :
    Computes o (fun i => pieceBit (f i) (h i) (c i)) :=
  v.left.ifz (a.look v.right) (b.look (v.left.prev.pair v.right))

theorem decision_pc (B : Catalog w) : Computes (bit w) (decision B) := by
  let i := ident (o:=bit w)
  let t := Weighted.fullTablePC B (original_pc i.left) i.left.right.right
  have p := Computes.tab (r:=fun i => pieceBit (lo (hi i)) (lo (hi (hi i))))
    ((bound_pc B).ap i.left)
    (piece_pc i.left.right.left i.left.right.right.left i.right)
  exact (t.right.look p).look i.right.right.right

def replay (B : Catalog w) : Catalogue w :=
  ⟨roster B,bound B,decision B,roster_pc B,bound_pc B,decision_pc B⟩

theorem original_key (r : Real M) (n j l : N M) :
    original (Catalogue.keyAt r n j l) = Weighted.keyAt n l r := by
  simp only [original,Catalogue.keyAt,Weighted.keyAt,lo_cp,hi_cp]

theorem contains_row (B : Catalog w) (a : i < bound B j) :
    contains ((replay B).rows j) i := by
  change contains (IU823FO.tab (bound B j) id) i
  exact ⟨i,by rw [lo_tab];exact a,look_tab (graph_exists (Num.norm (V.root M))) a⟩

theorem view_read (B : Catalog w) (t : Real M) (a : i < bound B j) :
    IU823FO.look ((replay B).view t j) i = bit t i := by
  have e : lo i ≤ i := by simpa only [Wang.lohi] using cpL (lo i) (hi i)
  change i < (replay B).use j at a
  rw [Catalogue.view,look_tab ((replay B).bitsIn t j) a,Catalogue.bitsAt,
    ite_eq_left (contains_row B (j:=j) (llt e a))]

theorem piece_read (B : Catalog w) (m : Real M) (j : N M) :
    IU823FO.tab (bound B j)
      (pieceBit (Cyl (first m) (bound B j)) ((replay B).view (rest m) j)) = Cyl m (bound B j) := by
  apply Cubical.tab_eq (piece_pc (kon (o:=bit m) _) (kon _) ident).1 (bitIn m)
  intro i z
  have h : cp (lo i) (hi i) < bound B j := by rw [Wang.lohi];exact z
  rcases casesN (lo i) with b|⟨a,b⟩
  · have q := llt (cpR _ _) h
    rw [pieceBit,ite_eq_left b,Cyl,look_tab (bitIn _) q,first_bit,←b,Wang.lohi]
  have u : a ≤ lo i := by rw [b];exact .inr (next _)
  rw [pieceBit,b,ite_eq_right (sn _),pred_s,view_read B _ (llt (cpMono u (refl _)) h),
    rest_bit,←b,Wang.lohi]

theorem read_exact (B : Catalog w) (m r : Real M) (n j l b : N M) :
    (replay B).admits r (first m) (rest m) n j l b ↔ Weighted.clopen B m n j b l r := by
  unfold Catalogue.admits
  by_cases p : Level n b
  · rw [and_iff_right p,Catalogue.query]
    let z := Catalogue.keyAt r n j l
    change decision B (cp z (cp (Cyl (first m) (bound B z))
      (cp ((replay B).view (rest m) z) b))) = 1 ↔ _
    have u := Weighted.fullTableRead B m n j l b r p
    simp only [decision,lo_cp,hi_cp,piece_read]
    simp only [z,bound,Catalogue.keyAt,original,Weighted.keyAt,
      Weighted.fullTable,lo_cp,hi_cp] at u ⊢
    exact u
  exact iff_of_false (fun q => p q.1) (fun q => p q.1)

end MartinLR.Replay
