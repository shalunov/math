import IU8101Fusion

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace ProductSpace
variable {B : ProductSpace M} {x y z : M.obj} {a b c n m : N M} {P Q : M.obj → Prop}

variable {r : M.obj}

def Converges (B : ProductSpace M) (r : M.obj) (b : N M) (j x : M.obj) :=
  M.mem x (read M B.X j) ∧ Tends M (read M B.Dm j)
    (fun i => read M (B.center (B.run r b i)) j) x

def limitAt (B : ProductSpace M) (r : M.obj) (b : N M) (j : M.obj) :=
  pick M.empty (B.Converges r b j)

theorem limitV (B : ProductSpace M) (r : M.obj) (b : N M) :
    V (base M) (B.limitAt r b) := by
  unfold limitAt Converges Tends Close Sets.atPair
  apply V.pick (V.const _)
  repeat' first | with_reducible apply centerV | with_reducible apply runN | fo2

theorem Dense.limit (d : B.Dense r) (p : B.Valid) (b : N M)
    {j : N M} (hj : M.mem j.v B.I) :
    B.Converges r b j.v (B.limitAt r b j.v) := by
  obtain ⟨_,q⟩ := p.2
  let t := q.atCoord j
  let f := fun i => read M (B.center (B.run r b i)) j.v
  have h (i) : M.mem (f i) (read M B.X j.v) := coord (p.point _) hj
  obtain ⟨G,a⟩ := IU641.FO.seq_exists (x:=f)
    ((B.centerV (B.runN r b (Num.norm (V.root M)))).rd (V.const _))
  have onG : On M M.omega G := (on_omega _ _).mpr (by
    rw [show (fun i : N M => read M G i.v) = f from funext (IU641.FO.seq_read a)]
    exact a)
  have e := t.complete G onG
  rw [show (fun i : N M => read M G i.v) = f from funext (IU641.FO.seq_read a)] at e
  obtain ⟨x,hx,l⟩ := e (by intro i; rw [IU641.FO.seq_read a]; exact h _) (d.cauchy p b hj)
  have s : B.Converges r b j.v x := ⟨hx,l⟩
  have u (y) (w : B.Converges r b j.v y) : y = x := by
    apply t.dense.2.2.2.1 _ _ w.1 hx
    intro n
    obtain ⟨k,g⟩ := w.2 (S n)
    obtain ⟨i,v⟩ := l (S n)
    exact t.dense.2.2.2.2 _ _ _ _ w.1 hx (h (plus k i)) (g _ (leP _ _)) (v _ (leQ _ _))
  rw [show B.limitAt r b j.v = x from pick_spec (p:=B.Converges r b j.v) s u]
  exact s

theorem Dense.fuse (d : B.Dense r) (p : B.Valid) (b : N M) :
    ∃ x, M.mem x B.Y ∧ B.Ball b x ∧ B.Core r x := by
  obtain ⟨_,q⟩ := p.2
  let z := tab M B.I (B.limitAt r b)
  obtain ⟨g,e⟩ := tab_spec B.I (B.limitV r b)
  have hz : M.mem z B.Y := by
    refine (mem_part _ _ _ _).mpr ⟨g,fun j hj => ?_⟩
    unfold z
    rw [e _ hj]
    exact (d.limit p b (j:=⟨j,p.1 _ hj⟩) hj).1
  have step (i : N M) : B.Ball (B.run r b i) z ∧
      ∃ a : N M, M.mem (cp i a).v r ∧ B.Ball a z := by
    let c := B.run r b (S i)
    obtain ⟨_,a,v,w⟩ := d.advance p b i
    have h : B.Near (lo c) (B.center c) z := by
      intro j hj u
      have l := (d.limit p b hj).2 (S (lo c))
      rw [← e j.v hj] at l
      obtain ⟨k,t⟩ := l
      let m := plus k (S i)
      have f : B.Ball c (B.center (B.run r b m)) :=
        d.nested p b (leQ k (S i)) _ (p.point _) (p.basic _)
      exact (q.atCoord j).dense.2.2.2.2 _ _ _ _
        (coord (p.point c) hj) (coord hz hj) (coord (p.point _) hj)
        (f j hj (ltS.mpr (.inr u))) (t m (leP _ _))
    exact ⟨(w z hz h).2,a,v,(w z hz h).1⟩
  refine ⟨z,hz,?_,fun i => (step i).2⟩
  have t := (step 0).1
  rwa [run,iter_zero _ (B.descend_step r)] at t

theorem Valid.baire (p : B.Valid) (b : N M) : ¬ B.Small (B.Ball b) := by
  rintro ⟨r,_,d,w⟩
  obtain ⟨x,h,u,t⟩ := d.fuse p b
  exact w x h u t

end ProductSpace
end IU8101.FO
