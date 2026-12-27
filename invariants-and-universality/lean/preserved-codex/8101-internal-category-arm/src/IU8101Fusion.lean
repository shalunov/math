import IU8101Small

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

/-- Each refinement leaves room for the limit inside the old ball
and inside a selected open of the required dense row. -/
def Move (B : ProductSpace M) (r : M.obj) (i b c : N M) :=
  i ≤ lo c ∧ ∃ a : N M, M.mem (cp i a).v r ∧
    ∀ y, M.mem y B.Y → B.Near (lo c) (B.center c) y → B.Ball a y ∧ B.Ball b y

theorem moveD (B : ProductSpace M) (r : M.obj) {i b c : Γ → N M}
    (u : Num A i) (v : Num A b) (w : Num A c) :
    D A (fun t => B.Move r (i t) (b t) (c t)) := by
  unfold Move
  repeat' first | with_reducible apply nearD | with_reducible apply ballD
                | with_reducible apply centerV | fo2

theorem Dense.move (d : B.Dense r) (p : B.Valid) (i b : N M) : ∃ c, B.Move r i b c := by
  obtain ⟨a,l,v⟩ := d i b
  obtain ⟨k,w⟩ := p.ball_open a _ (p.point a) (p.basic a)
  obtain ⟨c,h,_,g⟩ := p.shrink (p.point a) (plus i k)
  refine ⟨c,by rw [h]; exact ll (leP _ _) (.inr (next _)),a,l,fun y hy t => ?_⟩
  have u := w y hy (p.mono (p.point a) hy (leQ _ _) (g y hy t))
  exact ⟨u,v y hy u⟩

def descend (B : ProductSpace M) (r : M.obj) (i b : N M) :=
  pick 0 (Machine.Smallest (B.Move r i b))

theorem descend_step (B : ProductSpace M) (r : M.obj) : Step (B.descend r) := by
  intro Δ U i j d e
  unfold descend Machine.Smallest
  apply Num.pick
  repeat' first | with_reducible apply moveD | fo2

def run (B : ProductSpace M) (r : M.obj) (b : N M) := iter b (B.descend r)

theorem runN (B : ProductSpace M) (r : M.obj) (b : N M) {i : Γ → N M} (n : Num A i) :
    Num A (fun t => B.run r b (i t)) :=
  Num.iter (s:=fun _ => B.descend r) (Num.const b) n
    (B.descend_step r (Num.norm (V.last _).up) (Num.norm (V.last _)))

theorem Dense.advance (d : B.Dense r) (p : B.Valid) (b i : N M) :
    B.Move r i (B.run r b i) (B.run r b (S i)) := by
  let a := B.run r b i
  obtain ⟨c,k⟩ := Machine.least (P:=B.Move r i a)
    (B.moveD _ (Num.const _) (Num.const _) (Num.norm (V.root M))) (d.move p i a)
  have e : B.descend r i a = c := pick_spec (p:=Machine.Smallest (B.Move r i a))
    k (fun _ t => Machine.Smallest.eq t k)
  have f : B.run r b (S i) = c := (iter_succ b (B.descend_step r) i).trans e
  rw [f]
  exact k.1

theorem Dense.nested (d : B.Dense r) (p : B.Valid) (b : N M) (l : n ≤ m) :
    B.Ref (B.run r b m) (B.run r b n) := by
  apply D.ind (r:=fun i => n ≤ i → B.Ref (B.run r b i) (B.run r b n)) _ _ _ m l
  · exact (Num.le (Num.const _) (Num.norm (V.root M))).imp
      (B.refD (B.runN _ _ (Num.norm (V.root M))) (Num.const _))
  · intro t
    rw [anti t (zle _)]
    exact B.ref_self _
  intro i ih h
  rcases h with rfl|h
  · exact B.ref_self _
  obtain ⟨_,_,_,v⟩ := d.advance p b i
  intro y hy t
  exact ih (ltS.mp h) y hy (v y hy (p.mono (p.point _) hy (.inr (next _)) t)).2

theorem Dense.cauchy (d : B.Dense r) (p : B.Valid) (b : N M)
    {j : N M} (hj : M.mem j.v B.I) :
    Cauchy M (read M B.Dm j.v) (fun i => read M (B.center (B.run r b i)) j.v) := by
  intro n
  let k := plus (S j) n
  let c := B.run r b (S k)
  have v : k ≤ lo c := (d.advance p b k).1
  have u : j < lo c := Sle.mp (ll (leP _ _) v)
  have w (i) (h : S k ≤ i) := d.nested p b h _ (p.point _) (p.basic _)
  refine ⟨S k,fun i t l g => ?_⟩
  have e := p.chain (p.point _) (p.point _) (p.point c)
    (p.flip (p.point c) (p.point _) (w i l)) (p.flip (p.point c) (p.point _) (w t g))
  obtain ⟨_,q⟩ := p.2
  exact (q.atCoord j).dist.antitone (coord (p.point _) hj) (coord (p.point _) hj)
    (ll (leQ _ _) v) (e j hj u)

end ProductSpace
end IU8101.FO
