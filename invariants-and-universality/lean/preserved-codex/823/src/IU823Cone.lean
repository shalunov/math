import IU823BoardsFO
open IU16410
noncomputable section
namespace IU823FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 2500
variable {Γ Δ : Type u} {A : Ctx M Γ} {B : Ctx M Δ}
variable {p q : Γ → Prop} {f g : Γ → M.obj} {i j k : Γ → N M}

namespace Boards
variable {x : Real M} {s a b : Fn M}

def Played (s p q : Fn M) := ∀ i, q i = s (cp (cp i (history p q i)) (p i))
theorem board (hs : Computes (bit x) s)
    (ha : Computes (bit x) a) (hb : Computes (bit x) b)
    (z : a 0 = cp 0 0) (e : ∀ i, a (S i) = drive s x i (a i) (b i)) :
    ∃ p q : Fn M, Computes (bit x) p ∧ Computes (bit x) q ∧ Played s p q ∧
      ∀ i, word p q i = hi (a i) := by
  let p := fun i => flipWord x (hi (b i))
  let q := fun i => reply s i (lo (a i)) (p i)
  have hp : Computes (bit x) p := flipComp (Computes.self (bitIn x)) hb.right
  have hq : Computes (bit x) q := hs.ap ((Computes.ident.pair ha.left).pair hp)
  have ch (i) : history p q i = lo (a i) := by
    apply hist_calc (c:=fun j => lo (a j)) hp.1 hq.1 ha.left.1 _ _ i
    · rw [z,lo_cp]
    · intro j; rw [e]; exact lo_cp _ _
  refine ⟨p,q,hp,hq,fun i => ?_,?_⟩
  · rw [ch]; rfl
  · apply word_calc (c:=fun j => hi (a j)) hp.1 hq.1 ha.right.1
    · rw [z,hi_cp]
    · intro j; rw [e]; exact hi_cp _ _

theorem pair_of_plays (hs : Computes (bit x) s) :
    ∃ p q r t : Fn M, Computes (bit x) p ∧ Computes (bit x) q ∧ Played s p q ∧
      Computes (bit x) r ∧ Computes (bit x) t ∧ Played s r t ∧
      ∀ i, bx (bit (input p q) i) (bit (input r t) i) = bit x i := by
  have u := stateComp hs (Computes.self (bitIn x))
  have l : Computes (bit x) (L s x) := u.left
  have d : Computes (bit x) (R s x) := u.right
  obtain ⟨p,q,hp,hq,pq,w⟩ := board hs l d (startL hs.1 x) (stepL hs.1 x)
  obtain ⟨r,t,hr,ht,rt,v⟩ := board hs d (l.ap Computes.ident.succ) (startR hs.1 x) (stepR hs.1 x)
  refine ⟨p,q,r,t,hp,hq,pq,hr,ht,rt,fun i => ?_⟩
  have h := tll (next i) ((words hp.1 hq.1).size (S i))
  have k := tll (next i) ((words hr.1 ht.1).size (S i))
  rw [read_bit hp.1 hq.1 h,read_bit hr.1 ht.1 k,w,v,bxb]
  rw [w] at h
  exact (sync hs (S i)).2 i h

end Boards

theorem cone (I : Real M → M.obj)
    (down : ∀ x a b : Real M, TLe a b → M.mem (degree b) (I x) → M.mem (degree a) (I x))
    (joins : ∀ x a b : Real M, M.mem (degree a) (I x) → M.mem (degree b) (I x) →
      M.mem (degree (join a b)) (I x))
    (s : Fn M) (hs : Inside s)
    (win : ∀ p q : Fn M, Inside p → Inside q → Boards.Played s p q → ¬ bad I p q) :
    ∃ c : Real M, ∀ x, TLe c x → M.mem (degree x) (I x) := by
  refine ⟨code s,fun x hx => ?_⟩
  have useWin (p q : Fn M) (hp : Computes (bit x) p) (hq : Computes (bit x) q)
      (w : Boards.Played s p q) : M.mem (degree (input p q)) (I x) := by
    apply Classical.byContradiction
    exact fun h => win _ _ hp.1 hq.1 w ⟨x,hq.wit,h⟩
  obtain ⟨p,q,r,t,hp,hq,pq,hr,ht,rt,e⟩ := Boards.pair_of_plays (codeRead hs hx)
  exact down x x _ (xor_le _ _ _ e) (joins x _ _ (useWin _ _ hp hq pq) (useWin _ _ hr ht rt))
end IU823FO
