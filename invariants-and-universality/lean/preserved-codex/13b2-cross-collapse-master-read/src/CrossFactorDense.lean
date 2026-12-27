import CrossSecondFilter
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

open FixLabels StemCode
variable {G : Set M.obj} {H : Set V.obj} {s J t K L a q N D : M.obj} {A : Stock M}

variable {Z : Set M.obj} {p b x y : M.obj}

variable (z : Generic (tripleOrder A) Z)

theorem factor_dense {d : (Ext (factor_first z)).obj}
    (B : Presentation (successor A (factor_first z)))
    (density : DenseOn (Ext (factor_first z)) B.carrier B.edges d) :
    ∃ x, (Ext (factor_first z)).mem x d ∧ x ∈ secondFilter z := by
  let g := factor_first z
  let e := emb g
  obtain ⟨τ,rfl⟩ := as_name g d
  obtain ⟨P⟩ := triple_presentation A
  obtain ⟨E,r⟩ := M.cut P.carrier
    (push (pres M).carrier (push (pres M).edges (M.env τ)))
    (fun s => ∃ p b v, s 0 = M.ordered p b ∧ Checked M (s 1) b v ∧ Belongs M (s 2) p v (s 3))
    (by repeat first | apply dChecked | apply dBelongs | apply IU16410.ZFCModel.D.some | apply IU16410.ZFCModel.D.both |
        apply IU16410.ZFCModel.D.orderedEq)
  change ∀ x, M.mem x E ↔ M.mem x P.carrier ∧
    ∃ p b v, x = M.ordered p b ∧ Checked M (pres M).carrier b v ∧ Belongs M (pres M).edges p v τ at r
  obtain ⟨x,hx,k⟩ := z.ground E
  rcases k with hit|miss
  · obtain ⟨p,b,v,rfl,c,h⟩ := ((r _).mp hit).2
    refine ⟨e.j b,?_,p,b,hx,rfl⟩
    change g.mem (check (pres M) g b) (g.name τ)
    rw [check_eq (pres M) g c]
    exact (satisfaction (pres M) g (.mem 0 1) (push v (M.env τ))).mpr ⟨_,projects z hx,h⟩
  · obtain ⟨p,a,hp,ha,l,rfl⟩ := z.valid _ hx
    obtain ⟨y,hy,f⟩ := density.2 (e.j a) ((B.valid _).mpr ((e.mem _ _).mpr ha))
    obtain ⟨b,hb,rfl⟩ := (e.members A.Q _).mp ((B.valid _).mp (density.1 _ hy))
    obtain ⟨v,c⟩ := labels_total M (pres M).carrier b
    change g.mem (check (pres M) g b) (g.name τ) at hy
    rw [check_eq (pres M) g c] at hy
    obtain ⟨j,hj,t⟩ := (g.truth (push v (M.env τ)) (.mem 0 1)).mp hy
    obtain ⟨i,hi,u⟩ := (compare_at A g hb ha).mp ((B.edge _ _).mp f).2.2
    obtain ⟨w,hw,ok⟩ := on_hand g hb
    obtain ⟨m,hm,mi,mj⟩ := g.directed _ hi _ hj
    obtain ⟨n,hn,np,nw⟩ := g.directed _ (projects z hx) _ hw
    obtain ⟨q,_,qm,qn⟩ := g.directed _ hm _ hn
    have good := lower_hand ok (qn.trans nw)
    have edge := lower_edge (qm.trans mi).2.2 u
    have test := (interpret_iff (pres M) (.mem 0 1) (push v (M.env τ)) qm.1).mpr
      (IU11121.Forcing.monotone _ _ _ t (qm.trans mj))
    exact (miss _ ⟨good,z.valid _ hx,(step_simple _ _ _ _ _).mpr ⟨(qn.trans np).2.2,edge⟩⟩
      ((r _).mpr ⟨(P.valid _).mpr good,_,_,_,rfl,c,test⟩)).elim

end IU13B2.Dyadic.Cross
