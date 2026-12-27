import IU873Singleton
/-! Cyclic interleaving for any positive internal number of coordinates. -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1600000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}


def roundStep (m _ t : N M) :=
  if S (lo t) < m then cp (S (lo t)) (hi t) else cp 0 (S (hi t))
def splitAtN (m : N M) := iter (cp 0 0) (roundStep m)
def offset (m : N M) := iter 0 (fun _ v => plus v m)
def pos (m r j : N M) := plus (offset m j) r

theorem round_step (m : N M) : Step (roundStep m) := by
  intro Δ B j t _ v
  exact Num.cond (v.lo.s.lt (Num.const _)) (v.lo.s.cp v.hi) ((Num.const 0).cp v.hi.s)

theorem splitD (m : N M) (d : Num A i) : Num A (fun t => splitAtN m (i t)) :=
  Num.iter (s:=fun _ => roundStep m) (Num.const _) d
    (round_step m (Num.norm (V.last _)).up (Num.norm (V.last _)))
theorem offsetD (m : N M) (d : Num A i) : Num A (fun t => offset m (i t)) :=
  Num.iter (s:=fun _ _ v => plus v m) (Num.const _) d ((Num.norm (V.last _)).add (Num.const m))
theorem offset_step (m j : N M) : offset m (S j) = plus (offset m j) m :=
  iter_succ _ (s:=fun _ v => plus v m) (fun _ t => t.add (Num.const _)) _
theorem offset_zero (m : N M) : offset m 0 = 0 :=
  iter_zero _ (s:=fun _ v => plus v m) (fun _ t => t.add (Num.const _))

theorem comp_split (o : Fn M) (m : N M) : Computes o (splitAtN m) := by
  open Computes in
    exact loop (s:=fun _ => roundStep m) ident (kon _)
      (ident.right.right.left.succ.iflt (kon _)
        (ident.right.right.left.succ.pair ident.right.right.right)
        ((kon 0).pair ident.right.right.right.succ))

theorem comp_pos (o : Fn M) (m r : N M) : Computes o (pos m r) := by
  open Computes in
    exact (loop (s:=fun _ _ t => plus t m) ident (kon 0)
      (ident.right.right.add (kon m))).add (kon r)

theorem split_step (m t : N M) : splitAtN m (S t) = roundStep m t (splitAtN m t) :=
  iter_succ _ (round_step m) _

theorem split_inv {m : N M} (p : 0 < m) (t : N M) :
    lo (splitAtN m t) < m ∧ pos m (lo (splitAtN m t)) (hi (splitAtN m t)) = t := by
  apply D.ind (r:=fun k => lo (splitAtN m k) < m ∧
    pos m (lo (splitAtN m k)) (hi (splitAtN m k)) = k) _ _ _ t
  · let v := Num.norm (V.root M)
    let u := splitD m v
    exact (u.lo.lt (Num.const _)).and (((offsetD m u.hi).add u.lo).eq v)
  · simp only [splitAtN,iter_zero _ (round_step m),lo_cp,hi_cp,pos,offset_zero,p0]
    exact ⟨p,trivial⟩
  intro k h
  rw [split_step,roundStep]
  split
  next e =>
    rw [lo_cp,hi_cp,pos,ps]
    exact ⟨e,congrArg S h.2⟩
  next e =>
    have u := anti (Sle.mpr h.1) ((total _ _).resolve_right e)
    refine ⟨by rw [lo_cp]; exact p,?_⟩
    rw [lo_cp,hi_cp,pos,p0,offset_step]
    exact (congrArg (plus _) u.symm).trans ((ps _ _).trans (congrArg S h.2))

theorem split_pos {m r : N M} (h : r < m) (j : N M) :
    splitAtN m (pos m r j) = cp r j := by
  have aux (t : N M) (b : splitAtN m (offset m t) = cp 0 t) :
      ∀ u, u < m → splitAtN m (pos m u t) = cp u t := by
    intro u
    apply D.ind (r:=fun v => v < m → splitAtN m (pos m v t) = cp v t) _ _ _ u
    · let v := Num.norm (V.root M)
      exact (v.lt (Num.const _)).imp ((splitD m ((Num.const _).add v)).eq (v.cp (Num.const t)))
    · intro _; rwa [pos,p0]
    intro v e l
    have c := e (trans (next _) l)
    unfold pos at *
    rw [ps,split_step,c,roundStep,lo_cp,hi_cp,ite_eq_left l]
  apply aux j _ r h
  apply D.ind (r:=fun t => splitAtN m (offset m t) = cp 0 t) _ _ _ j
  · let v := Num.norm (V.root M)
    exact (splitD m (offsetD m v)).eq ((Num.const _).cp v)
  · rw [offset_zero,splitAtN,iter_zero _ (round_step _)]
  intro t b
  obtain e|⟨v,e⟩ := casesN m
  · exact (lt0 _ (e ▸ h)).elim
  have c := aux t b v (by rw [e];exact next _)
  unfold pos at c
  have k : plus (offset m t) m = S (plus (offset m t) v) := by rw [e,ps]
  rw [offset_step,k,split_step,c,roundStep,lo_cp,hi_cp,ite_eq_right (by rw [e];exact ir _)]

end IU873
