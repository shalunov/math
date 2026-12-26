import IU641Reply
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


variable {x R d : M.obj}

theorem follows_input {p q : Fn M} (hp : Inside p) (hq : Inside q) {w : M.obj}
    (pre : ∀ n, Pre (val M w n) (word p q (S n)))
    (gr : ∀ n, lo (val M w n) < lo (val M w (S n)))
    (bit : ∀ n i, lo (val M w n) ≤ i → i < lo (val M w (S n)) →
      (M.mem i.v x ↔ look (val M w (S n)) i ≠ 0)) :
    E0 M x (input p q).v := by
  have big (n) : n ≤ lo (val M w n) := by
    apply D.ind (r:=fun n => n ≤ lo (val M w n)) _ (zle _) _ n
    · fd
    exact fun i h => Sle.mpr (llt h (gr i))
  refine ⟨lo (val M w 0),?_⟩
  intro i l
  obtain ⟨n,u,t⟩ := first_exists (p:=fun n => i < lo (val M w (S n)))
    (by fd) ⟨i,tll (next _) (big _)⟩
  have b : lo (val M w n) ≤ i := by
    rcases casesN n with rfl|⟨j,rfl⟩
    · exact l
    · exact (total _ _).elim id fun h => (t j (next _) h).elim
  have e : stream p q i = look (val M w (S n)) i :=
    ((words hp hq).readout (tll u (pre (S n)).1)).trans ((pre (S n)).2 _ u).symm
  unfold input
  rw [bit n i b u,(hp.stream hq).spec.2,e]

theorem via_moves {H : M.obj} (first : N M)
    (hit : ∀ k w, Follows M R x k w (val M d (cp k w))) :
    ∃ h w m : M.obj, val M h 0 = 0 ∧ val M w 0 = first ∧
      (∀ n, val M h (S n) = val M H (cp (cp n (val M h n)) (val M m n))) ∧
      (∀ n, val M w (S n) = jump M R (cp n (val M h n)) (val M w n) (val M m n)) ∧
      (∀ n, lo (val M w n) < lo (val M w (S n))) ∧
      ∀ n i, lo (val M w n) ≤ i → i < lo (val M w (S n)) →
        (M.mem i.v x ↔ look (val M w (S n)) i ≠ 0) := by
  obtain ⟨h,w,m,a,b,c,e,f⟩ := dynamics M R H d first
  refine ⟨h,w,m,a,b,e,f,?_,?_⟩
  · intro n
    rw [f,jump]
    exact trans (grow _ _) (grow _ _)
  · intro n
    rw [f,c]
    exact hit _ _

theorem playsII (M : Model.{u}) (s : M.obj) :
    ∃ r, M.mem r (cantor M) ∧ DenseCode M r ∧
      ∀ x, Through M r x → ∃ p q : Fn M, Inside p ∧ Inside q ∧
        (∀ n, q n = val M s (cp (cp n (history p q n)) (p n))) ∧ E0 M x (input p q).v := by
  obtain ⟨R,er⟩ := graph_exists (t:=fun k => lo (val M s k)) (by fd)
  obtain ⟨H,eh⟩ := graph_exists (t:=fun k => cp (hi (lo k)) (cp (hi k) (val M s k))) (by fd)
  obtain ⟨r,a,b,g⟩ := reply_graph M R
  refine ⟨r,a,b,?_⟩
  intro x hx
  obtain ⟨d,u⟩ := g _ hx
  obtain ⟨h,w,m,h0,w0,step,eq,gr,bit⟩ := via_moves (H:=H) 0 u
  let p := val M m
  let q (n : N M) := val M s (cp (cp n (val M h n)) (p n))
  have hp : Inside p := fnVal _ _
  have hq : Inside q := graph_exists (by unfold q p; fd)
  have hist (n) : history p q n = val M h n := by
    apply hist_calc hp hq (fnVal _ _) h0 _ n
    intro j
    rw [step,eh.val_eq,lo_cp,hi_cp,hi_cp]
  have we (n) : word p q n = val M w n := by
    apply word_calc hp hq (fnVal _ _) w0 _ n
    intro j
    rw [eq,jump,er.val_eq]
  refine ⟨_,_,hp,hq,fun n => by rw [hist n],follows_input hp hq ?_ gr bit⟩
  intro n
  rw [← we n]
  exact (words hp hq).pre n

theorem playsI (M : Model.{u}) (s : M.obj) :
    ∃ r, M.mem r (cantor M) ∧ DenseCode M r ∧
      ∀ x, Through M r x → ∃ p q : Fn M, Inside p ∧ Inside q ∧
        (∀ n, p n = val M s (cp n (history p q n))) ∧ E0 M x (input p q).v := by
  let update (k : N M) := cp (hi (lo k)) (cp (val M s (lo k)) (cp (hi k) 0))
  obtain ⟨H,eh⟩ := graph_exists (t:=update) (by unfold update; fd)
  obtain ⟨R,er⟩ := graph_exists (t:=fun k => val M s (cp (S (lo (lo k))) (val M H k))) (by fd)
  obtain ⟨r,a,b,g⟩ := reply_graph M R
  refine ⟨r,a,b,?_⟩
  intro x hx
  obtain ⟨d,u⟩ := g _ hx
  obtain ⟨h,w,m,h0,w0,step,eq,gr,bit⟩ := via_moves (H:=H) (put 0 (val M s (cp 0 0))) u
  let p (n : N M) := val M s (cp n (val M h n))
  let q (n : N M) := cp (val M m n) 0
  have hp : Inside p := graph_exists (by unfold p; fd)
  have hq : Inside q := graph_exists (by unfold q; fd)
  have hist (n) : history p q n = val M h n := by
    apply hist_calc hp hq (fnVal _ _) h0 _ n
    intro j
    rw [step,eh.val_eq]
    unfold update
    rw [lo_cp,hi_cp,hi_cp]
  have we (n) : val M w n = put (word p q n) (p n) := by
    apply D.ind (r:=fun n => val M w n = put (word p q n) (p n)) _ _ _ n
    · apply Num.eq
      · fo
      apply Num.put
      · apply Num.word (FnV.fixed hp) (FnV.fixed hq); fo
      · exact (FnV.fixed hp).call (by fo)
    · rw [w0,word_zero hp hq]
      unfold p
      rw [h0]
    intro j ih
    rw [eq,jump,er.val_eq,lo_cp,lo_cp,ih,word_s hp hq]
    unfold p q
    rw [lo_cp,step]
  refine ⟨_,_,hp,hq,fun n => by rw [hist n],follows_input hp hq ?_ gr bit⟩
  intro n
  rw [we n,word_s hp hq]
  exact prePut _ _

end IU641.FO
