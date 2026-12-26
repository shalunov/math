import IU882Diagonal
import IU882Arrays
open IU16410 IU823FO Classical
noncomputable section
namespace IU882
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

namespace Predict
variable {x : Real M} {s : Fn M}
def play (p q : Fn M) := join (tape p) (tape q)
def headTape (a : N M) (r : Real M) (n : N M) :=
  if n = 0 then a else bit r (pred n)
theorem headComp (a : N M) (x : Real M) : Computes (bit x) (headTape a x) :=
  Computes.ident.ifz (Computes.kon _) ((Computes.self (bitIn x)).ap Computes.ident.prev)
theorem headLe (a : N M) (x : Real M) : TLe x (tape (headTape a x)) := by
  apply ((Computes.self (bitIn (tape (headTape a x)))).ap Computes.ident.succ).cong
  intro i
  simp only [(headComp a x).1.bit_tape,headTape,sn,ite_false,pred_s,bit_bool]
theorem tapeLe {p : Fn M} (h : Computes (bit x) p) : TLe (tape p) x :=
  h.bool.cong fun i => (h.1.bit_tape i).symm

/-- Resolve both players' next moves in their actual history encoding. -/
theorem run {p q : N M → N M → N M}
    (a : Computes (bit x) (fun i => p (lo i) (hi i)))
    (b : Computes (bit x) (fun i => q (lo i) (hi i))) :
    ∃ f g, Computes (bit x) f ∧ Computes (bit x) g ∧
      (∀ n, f n = p n (history f g n)) ∧ (∀ n, g n = q n (history f g n)) := by
  let advance := fun n h => cp h (cp (p n h) (q n h))
  let H := iter 0 advance
  have hc : Computes (bit x) H :=
    Computes.loop (s:=fun _ => advance) Computes.ident (Computes.kon 0)
      (Computes.ident.right.right.pair
        ((a.ap Computes.ident.right).pair (b.ap Computes.ident.right)))
  have hs : Step advance := by
    intro Γ A i j u v
    have e := (FnV.fixed a.1).call (u.cp v)
    have l := (FnV.fixed b.1).call (u.cp v)
    simp only [lo_cp,hi_cp] at e l
    exact v.cp (e.cp l)
  have h1 : Computes (bit x) (fun n => p n (H n)) :=
    (a.ap (Computes.ident.pair hc)).cong (by intro i; rw [lo_cp,hi_cp])
  have h2 : Computes (bit x) (fun n => q n (H n)) :=
    (b.ap (Computes.ident.pair hc)).cong (by intro i; rw [lo_cp,hi_cp])
  have eq := hist_calc h1.1 h2.1 hc.1 (iter_zero _ hs) (iter_succ _ hs)
  exact ⟨_,_,h1,h2,fun n => by rw [eq],fun n => by rw [eq]⟩

theorem first {s : Fn M} (c : Computes (bit x) s) (a : N M) :
    ∃ p q : Fn M, Inside p ∧ Inside q ∧
      (∀ n, p n = s (cp n (history p q n))) ∧
      p 0 = s (cp 0 0) ∧ q 0 = a ∧ degree (play p q) = degree x := by
  obtain ⟨p,q,h,k,e,f⟩ := run (p:=fun i j => s (cp i j)) (q:=fun i _ => headTape a x i)
    (c.ap (Computes.ident.left.pair Computes.ident.right)) ((headComp a x).ap Computes.ident.left)
  have t : q = headTape a x := funext f
  refine ⟨p,q,h.1,k.1,e,by rw [e,hist_zero h.1 k.1],by simp [t,headTape],?_⟩
  apply (degree_eq _ _).mpr
  exact ⟨join_le (tapeLe h) (tapeLe k),
    (show TLe x (tape q) from by rw [t]; exact headLe _ _).trans (join_r _ _)⟩

theorem second {s : Fn M} (c : Computes (bit x) s) (a : N M) :
    ∃ p q : Fn M, Inside p ∧ Inside q ∧
      (∀ n, q n = s (cp (cp n (history p q n)) (p n))) ∧
      p 0 = a ∧ q 0 = s (cp (cp 0 0) a) ∧ degree (play p q) = degree x := by
  have h0 := (headComp a x).ap Computes.ident.left
  obtain ⟨p,q,h,k,e,f⟩ := run (p:=fun i _ => headTape a x i)
    (q:=fun i j => s (cp (cp i j) (headTape a x i))) h0
      (c.ap ((Computes.ident.left.pair Computes.ident.right).pair h0))
  have t : p = headTape a x := funext e
  have g (n) : q n = s (cp (cp n (history p q n)) (p n)) := by rw [f n,e n]
  have pa : p 0 = a := by simp [t,headTape]
  refine ⟨p,q,h.1,k.1,g,pa,by rw [g,hist_zero h.1 k.1,pa],?_⟩
  apply (degree_eq _ _).mpr
  exact ⟨join_le (tapeLe h) (tapeLe k),
    (show TLe x (tape p) from by rw [t]; exact headLe _ _).trans (join_l _ _)⟩

def Miss (G : M.obj) (p q : Fn M) :=
  ¬ (q 0 = 0 ↔ M.mem (p 0).v (read M G (degree (play p q))))

theorem game (G : M.obj) :
    ∃ W, (∀ z, M.mem z W → ∃ p q, pairPlay (M:=M) p q z) ∧
    ∀ p q : Fn M, Inside p → Inside q →
      ((∃ z, pairPlay p q z ∧ M.mem z W) ↔ Miss G p q) := by
  let B := M.power (M.power (M.power M.omega))
  let P := fun z => ∃ f g, z = M.ordered f g ∧ Graph (val M f) f ∧
    Graph (val M g) g ∧ Miss G (val M f) (val M g)
  have d : D (base M) P := by
    unfold P Miss play
    repeat' first | with_reducible apply FnV.tape | fo882
  obtain ⟨W,e⟩ := sep (M.power (M.power B)) d
  refine ⟨W,fun z hz => ?_,fun p q hp hq => ⟨?_,?_⟩⟩
  · obtain ⟨f,g,eq,u,v,_⟩ := ((e _).mp hz).2
    exact ⟨_,_,f,g,u,v,eq⟩
  · rintro ⟨z,⟨u,v,a,b,rfl⟩,hz⟩
    obtain ⟨f,g,eq,_,_,l⟩ := ((e _).mp hz).2
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) eq
    rwa [a.fun_eq,b.fun_eq] at l
  · intro k
    obtain ⟨f,a⟩ := hp
    obtain ⟨g,b⟩ := hq
    refine ⟨_,⟨_,_,a,b,rfl⟩,(e _).mpr ⟨?_,f,g,rfl,by rwa [a.fun_eq],
      by rwa [b.fun_eq],by rwa [a.fun_eq,b.fun_eq]⟩⟩
    have u : M.mem f B := graph_bound a
    have v : M.mem g B := graph_bound b
    apply (M.power_spec _ _).mpr
    intro x hx
    rcases (M.pair_spec _ _ _).mp hx with rfl|rfl <;>
      apply (M.power_spec _ _).mpr <;> intro y hy <;>
      rcases (M.pair_spec _ _ _).mp hy with rfl|rfl <;> assumption
end Predict
end IU882
