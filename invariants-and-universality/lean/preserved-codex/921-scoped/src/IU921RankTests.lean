import IU921Quantifiers

open Primrec
namespace InvariantsUniversality.TypicalConstantSelection

variable {α : Type} [Primcodable α]
    {T N : Tree} {u v : Word} {s : α → Word} {p q : α → Duo}
    {m i : α → ℕ} {a b : α → State}

theorem cp_grows (hp : Primrec p) (hq : Primrec q) :
    ComputablePred fun z => Grows (p z) (q z) := by
  apply cp_and (cp_prefix (fst.comp hp) (fst.comp hq))
  apply cp_and (cp_prefix (snd.comp hp) (snd.comp hq))
  exact cp_and (nat_lt.comp (list_length.comp (fst.comp hp))
    (list_length.comp (fst.comp hq))).computablePred
    (Primrec.eq.comp (list_length.comp (fst.comp hq))
      (list_length.comp (snd.comp hq))).computablePred

theorem pr_cut (hp : Primrec p) (hi : Primrec i) :
    Primrec fun z => cut (p z) (i z) :=
  (list_take.comp hi (fst.comp hp)).pair (list_take.comp hi (snd.comp hp))

theorem cp_valid (ht : ComputablePred T) (hs : Primrec s) (hp : Primrec p) :
    ComputablePred fun z => Valid T u v (s z) (p z) := by
  have l := list_length.comp (fst.comp hp)
  apply cp_and (cp_imp (nat_le.comp (const u.length) l).computablePred
    (Primrec.eq.comp (list_take.comp (const u.length) (fst.comp hp)) (const u)).computablePred)
  apply cp_and (cp_imp (nat_le.comp (const v.length) l).computablePred
    (Primrec.eq.comp (list_take.comp (const v.length) (snd.comp hp)) (const v)).computablePred)
  apply cp_and (cp_imp (nat_le.comp (list_length.comp hs) l).computablePred
    (Primrec.eq.comp (list_take.comp (list_length.comp hs) (fst.comp hp)) hs).computablePred)
  apply cp_ball (nat_add.comp l (const 1))
  exact cp_comp ht (pr_cut (hp.comp fst) snd)

theorem pr_query (hm : Primrec m) (hp : Primrec p) (hi : Primrec i) :
    Primrec fun z => query (m z) (p z) (i z) :=
  Primrec.ite (Primrec.eq.comp hm (const 0)) (list_take.comp hi (fst.comp hp))
    (pr_decodeD.comp ((list_getD 0).comp (fst.comp hp) hi))

theorem cp_accept (hn : ComputablePred N) (hm : Primrec m) (hp : Primrec p) (hi : Primrec i) :
    ComputablePred fun z => Accept N (m z) (p z) (i z) := by
  have e := (Primrec.eq.comp hm (const 0)).computablePred
  have hq := pr_query hm hp hi
  apply cp_and (cp_imp e (cp_comp hn (pr_cut hp hi)))
  apply cp_imp e.not
  exact cp_and (Primrec.eq.comp (list_length.comp hq) hm).computablePred
    (nat_le.comp hi ((list_getD 0).comp hq (nat_sub.comp hm (const 1)))).computablePred

theorem pr_row (ha : Primrec a) (hi : Primrec i) : Primrec fun z => row (a z) (i z) :=
  (list_getD ([],[])).comp (snd.comp (snd.comp ha)) hi

theorem cp_next (ht : ComputablePred T) (hn : ComputablePred N)
    (hb : Primrec b) (ha : Primrec a) :
    ComputablePred fun z => Next T N u v (b z) (a z) := by
  have hp := fst.comp (snd.comp hb)
  apply cp_and (Primrec.eq.comp (fst.comp hb) (fst.comp ha)).computablePred
  apply cp_and (cp_grows (fst.comp (snd.comp ha)) hp)
  apply cp_ball (list_length.comp (fst.comp hp))
  have hm := (fst.comp hb).comp (fst (β := ℕ))
  apply cp_and (cp_accept hn hm (hp.comp fst) snd)
  apply cp_and (cp_grows (pr_row (ha.comp fst) snd) (pr_row (hb.comp fst) snd))
  exact cp_valid ht (pr_query hm (hp.comp fst) snd) (pr_row (hb.comp fst) snd)

theorem both_rules (ht : ComputablePred T) (hn : ComputablePred N) :
    Both fun f (_ : α) => Rules T N u v (bit f) := by
  unfold Rules
  apply both_all
  apply both_all
  apply both_all
  have h : Primrec (fun z : ((α × State) × Word) × Duo =>
      (z.1.1.2,z.1.2,z.2)) := (snd.comp (fst.comp fst)).pair ((snd.comp fst).pair snd)
  apply Both.iff (both_bit.comp h)
  apply both_ex
  apply Both.inter (both_cp (cp_grows (snd.comp fst) snd))
  apply Both.inter (both_cp (cp_valid ht (snd.comp (fst.comp fst)) snd))
  apply both_all
  apply Both.imp (both_cp (cp_next ht hn snd (snd.comp (fst.comp (fst.comp (fst.comp fst))))))
  exact both_bit.comp (snd.pair ((snd.comp (fst.comp (fst.comp fst))).pair (snd.comp fst)))

theorem both_allowed (hs : Primrec s) : Both fun f z => Allowed (bit f) (s z) := by
  unfold Allowed
  apply both_all
  exact both_bit.comp ((snd.pair (const (([],[]),[]))).pair ((hs.comp fst).pair (const ([],[]))))

theorem both_viable (hs : Primrec s) : Both fun f z => Viable (Allowed (bit f)) (s z) := by
  unfold Viable
  apply both_all
  apply both_ex
  apply Both.inter (both_cp (cp_prefix (hs.comp (fst.comp fst)) snd))
  apply Both.inter (both_cp (nat_le.comp (snd.comp fst) (list_length.comp snd)).computablePred)
  unfold InTree
  apply both_all
  apply Both.imp (both_cp (nat_le.comp snd (list_length.comp (snd.comp fst))).computablePred)
  exact both_allowed (list_take.comp snd (snd.comp fst))

theorem pr_snoc (hs : Primrec s) (hi : Primrec i) : Primrec fun z => s z ++ [i z] :=
  list_append.comp hs (list_cons.comp hi (const []))

theorem both_least (hs : Primrec s) (hi : Primrec i) :
    Both fun f z => Least (Allowed (bit f)) (s z) (i z) := by
  apply Both.inter (both_viable (pr_snoc hs hi))
  apply both_all
  apply Both.imp (both_cp (nat_lt.comp snd (hi.comp fst)).computablePred)
  exact (both_viable (pr_snoc (hs.comp fst) snd)).neg

theorem both_chosen (hs : Primrec s) :
    Both fun f z => Chosen (Allowed (bit f)) (s z) := by
  unfold Chosen
  apply both_all
  apply Both.imp (both_cp (nat_lt.comp snd (list_length.comp (hs.comp fst))).computablePred)
  exact both_least (list_take.comp snd (hs.comp fst)) ((list_getD 0).comp (hs.comp fst) snd)

end InvariantsUniversality.TypicalConstantSelection
