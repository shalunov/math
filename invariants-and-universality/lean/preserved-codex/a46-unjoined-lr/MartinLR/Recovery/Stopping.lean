import MartinLR.Recovery.Swap
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

variable {e l : N M}

/-- Bounded proof-table evaluator. At stage l only the first l bits of
the variable tape are consulted. The first oracle is unrestricted. -/
def Ticket (x : Real M) (e n q : N M) :=
  Finite.Verified x (lo q) ∧ Finite.Row (lo q) e n (hi q) ∧ Level n (hi q)

def Returned (x : Real M) (e n l : N M) :=
  n ≤ l ∧ ∃ q, q < S l ∧ Ticket x e n q

def Stop (b : Real M) (e n l : N M) (s : Real M) :=
  Machine.Smallest (Returned (join b s) e n) l

theorem returnedPC (x : Real M) (e n : N M) :
    Check (bit x) (Returned x e n) := by
  apply Check.both (Check.le (kon n) ident)
  apply checkSome (T:=fun _ q => Ticket x e n q) _ ident.succ
  exact (Finite.verifiedPC x ident.right.left).both
    ((Finite.rowPC ident.right.left (kon e) (kon n) ident.right.right).both
      (levelPC (kon n) ident.right.right))

theorem stopPC (b s : Real M) (e n : N M) :
    Check (bit (join b s)) (fun l => Stop b e n l s) :=
  (returnedPC _ _ _).both (checkEvery (T:=fun _ j => ¬Returned (join b s) e n j)
    ((returnedPC _ _ _).pre ident.right).neg ident)

theorem returnedD (b : Real M) (e n : N M) :
    ChoiceDef M (fun l s => Returned (join b s) e n l) := by
  intro Γ A i z a u
  apply D.and ((Num.const _).le a)
  apply D.exN
  let q := Num.norm (V.last A)
  exact (q.lt a.up.s).and ((Finite.validD ((RV.const b).join u.up) q.lo).and
    ((Finite.rowD q.lo (Num.const _) (Num.const _) q.hi).and
      (IU821FO.levelD (Num.const _) q.hi)))

theorem stopD (b : Real M) (e n : N M) : ChoiceDef M (Stop b e n) := by
  intro Γ A i z a u
  apply D.and (returnedD b e n a u)
  apply D.allN
  let j := Num.norm (V.last A)
  exact (j.lt a.up).imp (returnedD b e n j u.up).neg

theorem ticket_transfer {q : N M} (a : Agree s t l) (h : q < S l)
    (v : Ticket (join b s) e n q) : Ticket (join b t) e n q :=
  ⟨(Joint.verified_local (t:=lo q) (X:=join b s) (Y:=join b t) (join_window (fun _ _ => rfl)
    (a.mono (ll (lo_le _) (ll (lo_le _) (ltS.mp h)))))).mp v.1,v.2⟩

theorem return_local (b : Real M) (e n l : N M) :
    Local l (fun s => Returned (join b s) e n l) := by
  rintro s t a ⟨v,q,h,p⟩
  exact ⟨v,q,h,ticket_transfer a h p⟩

theorem stop_local (b : Real M) (e n l : N M) : Local l (Stop b e n l) :=
  fun s t a v => ⟨return_local b e n l s t a v.1,
    fun j h k => v.2 j h (return_local b e n j t s
      (fun i w => (a i (trans w h)).symm) k)⟩

theorem exists_stop (a : Finite.Implements (join b s) e f) (h : Level n (f n)) :
    ∃ l, Stop b e n l s := by
  obtain ⟨u,v,d⟩ := (a n _).mpr rfl
  apply Machine.least (P:=Returned (join b s) e n)
    (returnedD b e n (Num.norm (V.root M)) (RV.const s))
  exact ⟨plus n (cp u (f n)),leP ..,cp u (f n),ltS.mpr (leQ ..),by
    simp only [Ticket,lo_cp,hi_cp];exact ⟨v,d,h⟩⟩

theorem stopped_cell {g : Fn M} (a : Finite.Implements (join b s) e f)
    (h : Stop b e n l s) (v : Agree s t l) (u : Finite.Implements (join b t) e g) :
    Stop b e n l t ∧ n ≤ l ∧ f n = g n := by
  obtain ⟨z,q,y,d⟩ := h.1
  have w := ticket_transfer v y d
  exact ⟨stop_local _ _ _ _ _ _ v h,z,(a.read d.1 d.2.1).trans (u.read w.1 w.2.1).symm⟩

theorem stopped_weight (w : Local n P) (b : Real M) (e l : N M) :
    Local l (fun s => Stop b e n l s ∧ P s) :=
  fun s t v h => ⟨stop_local _ _ _ _ s t v h.1,w s t (v.mono h.1.1.1) h.2⟩

theorem disjoint_stops (a : Stop b e n l s) (q : Stop b e n k t)
    (v : Agree s t l) : l = k :=
  Machine.Smallest.eq (stop_local _ _ _ _ _ _ v a) q

end MartinLR.Recovery
