import IU881Tracks
/-! Primitive recursion and pairing in the prefix computation. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}

open IU821FO Computes
variable {p c y : Real M} {o G L B F' f' g' h' : Fn M}


def couple (G L : Fn M) (t : N M) :=
  if G t = 0 then 0 else if L t = 0 then 0 else S (cp (pred (G t)) (pred (L t)))

theorem couple_comp (a : Computes o G) (b : Computes o L) :
    Computes o (couple G L) :=
  a.ifz (kon _) (b.ifz (kon _) (a.prev.pair b.prev).succ)

theorem couple_tracks (a : tracks y G f') (b : tracks y L g') :
    tracks y (couple G L) (fun i => cp (f' i) (g' i)) := by
  intro i; obtain ⟨d,m,e⟩ := a i; obtain ⟨u,l,t⟩ := b i
  have r (n) (v : sample G y i n = S (f' i)) (w : sample L y i n = S (g' i)) :
      sample (couple G L) y i n = S (cp (f' i) (g' i)) := by
    unfold sample at *
    rw [couple,v,w,ite_eq_right (sn _),ite_eq_right (sn _),pred_s,pred_s]
  refine ⟨fun n => ?_,plus m l,fun n h => r n (e n (ll (leP _ _) h))
    (t n (ll (leQ _ _) h))⟩
  rcases d n with z|z
  · exact .inl (ite_eq_left z)
  rcases u n with w|w
  · left; unfold sample at *; rw [couple,z,w,ite_eq_right (sn _),ite_eq_left rfl]
  exact .inr (r n z w)

def iterSeq (L : Fn M) (i w j t : N M) :=
  if t = 0 then 0 else L (cp (cp i (cp j (pred t))) w)

def iterTest (G L : Fn M) (t : N M) :=
  iter (G (cp (lo (lo t)) (hi t))) (iterSeq L (lo (lo t)) (hi t)) (hi (lo t))

theorem seq_step (a : Inside L) (i w : N M) : Step (iterSeq L i w) :=
  fun u v => Num.cond (v.eq (Num.const _)) (Num.const _)
    ((FnV.fixed a).call (((Num.const _).cp (u.cp v.pred)).cp (Num.const _)))

theorem iter_comp (a : Computes o G) (b : Computes o L) : Computes o (iterTest G L) := by
  have i := ident (o:=o)
  exact loop (s:=fun t => iterSeq L (lo (lo t)) (hi t))
    i.left.right (a.ap (i.left.left.pair i.right))
    (i.right.right.ifz (kon _) (b.ap ((i.left.left.left.pair
      (i.right.left.pair i.right.right.prev)).pair i.left.right)))

theorem step_inside (h : Inside g') (i : N M) : Step (fun j t => g' (cp i (cp j t))) :=
  fun u v => (FnV.fixed h).call ((Num.const _).cp (u.cp v))

def certify (a : Fn M) (b : N M) :=
  (∀ n, a n = 0 ∨ a n = S b) ∧ ∃ m, ∀ n, m ≤ n → a n = S b

theorem certifyD {a : Γ → Fn M} (u : FnV A a) (v : Num A i) :
    D A fun t => certify (a t) (i t) := by
  have n := Num.norm (V.last A)
  have j := Num.norm (V.last A.up)
  apply D.and
  · apply D.allN
    exact ((u.up.call n).eq (Num.const _)).or ((u.up.call n).eq v.up.s)
  apply D.exN; apply D.allN
  exact (n.up.le j).imp ((u.up.up.call j).eq v.up.up.s)

theorem recursion_tracks (a : tracks y G f') (b : tracks y L g')
    (d : Inside G) (e : Inside L) (g : Inside g') :
    tracks y (iterTest G L) (fun i =>
      iter (f' (lo i)) (fun j t => g' (cp (lo i) (cp j t))) (hi i)) := by
  intro r
  let i := lo r
  let u := fun j t => g' (cp i (cp j t))
  have v : Step u := step_inside g i
  let res := iter (f' i) u
  let s := fun n => iterSeq L i (Cyl y n)
  let z := fun j n => iter (sample G y i n) (s n) j
  have q (n) : Step (s n) := seq_step e _ _
  have t (j) : certify (z j) (res j) := by
    apply D.ind (r:=fun j => certify (z j) (res j)) _ _ _ j
    · have p := Num.norm (V.root M)
      have k := Num.norm (V.last (base M))
      apply certifyD _ (Num.iter (s:=fun _ => u) (Num.const _) p
        (v (Num.norm (V.last _).up) (Num.norm (V.last _))))
      apply Num.iter (s:=fun t => s (asN M t.2)) (sampleN d y (Num.const _) k) p.up
      have w := Num.norm (V.last (base M).up.up)
      exact Num.cond (w.eq (Num.const _)) (Num.const _)
        ((FnV.fixed e).call (((Num.const _).cp ((Num.norm (V.last _)).up.cp w.pred)).cp
          (cylD (RV.const y) k.up.up)))
    · have z0 : z 0 = sample G y i := funext fun n => iter_zero _ (q n)
      rw [z0,show res 0 = f' i from iter_zero _ v]
      exact a i
    intro j ih
    have l (n) : z (S j) n = s n j (z j n) := iter_succ _ (q n) _
    have h : res (S j) = u j (res j) := iter_succ _ v _
    rw [h]
    obtain ⟨d',m,c⟩ := ih
    obtain ⟨v',k,f⟩ := b (cp i (cp j (res j)))
    have r' (n) (a' : z j n = S (res j)) :
        z (S j) n = sample L y (cp i (cp j (res j))) n := by
      rw [l]; unfold s iterSeq; rw [a',ite_eq_right (sn _),pred_s]; rfl
    refine ⟨fun n => ?_,plus m k,fun n e' => (r' n (c n (ll (leP _ _) e'))).trans
      (f n (ll (leQ _ _) e'))⟩
    rcases d' n with w|w
    · exact .inl ((l n).trans (ite_eq_left w))
    rw [r' n w]; exact v' n
  have x (n) : sample (iterTest G L) y r n = z (hi r) n := by
    unfold sample iterTest; rw [lo_cp,hi_cp]; rfl
  exact ⟨fun n => by rw [x]; exact (t _).1 n,by
    obtain ⟨m,u'⟩ := (t (hi r)).2; exact ⟨m,fun n h => (x n).trans (u' n h)⟩⟩

end IU881.Freeze
