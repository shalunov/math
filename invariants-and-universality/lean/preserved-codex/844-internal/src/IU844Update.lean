import IU844Advantage
namespace IU844
universe u
variable {M : Type u} [L.Structure M] {A : Arithmetic M}
variable {i j k n r m : Num A} {b R Y U V W p a s y t x z f B u : M}
set_option maxHeartbeats 28000000
set_option maxRecDepth 7400

def Duplicate (l t v : M) : Prop :=
  ∃ a s d, Ordered a s t ∧ (∀ x, x ∈ᵐ d ↔ x ∈ᵐ s ∨ x = l) ∧ Ordered a d v

theorem FO.duplicate (l : M) : Internal₂ (Duplicate l) := by
  intro α t v ht hv
  unfold Duplicate
  inside

theorem HitSubset.fresh (h : HitSubset x p a s) (zf : ZF M) : ¬ x ∈ᵐ s :=
  fun xs => zf.not_mem_self x (h x xs).1

theorem HitSubset.step {l : M} (h : HitSubset x p a s) (sl : Succ x l)
    (eq : PrefixEq p f x) : HitSubset l f a s := by
  intro v vs
  obtain ⟨vx,y,vy,ya⟩ := h v vs
  exact ⟨sl.sub v vx,y,(eq v vx y).1 vy,ya⟩

theorem Tokens.copy (h : Tokens R i.val p U) (sb : Size B j) (sub : Sub B U) :
    ∃ X, Size X j ∧ Disj U X ∧ ∀ v, v ∈ᵐ X ↔ ∃ t, t ∈ᵐ B ∧ Duplicate i.val t v := by
  have tt : ∀ t, t ∈ᵐ B → ∃! v, Duplicate i.val t v := by
    intro t tb
    obtain ⟨a,s,_,_,o⟩ := (h t).1 (sub t tb)
    obtain ⟨d,hd⟩ := A.zf.adjoin s i.val
    obtain ⟨v,e⟩ := A.zf.ordered a d
    refine ⟨v,⟨a,s,d,o,hd,e⟩,?_⟩
    rintro w ⟨a',s',d',o',hd',e'⟩
    obtain ⟨rfl,rfl⟩ := o.inj o'
    obtain rfl := A.zf.ext d d' (fun x => (hd x).trans (hd' x).symm)
    exact A.zf.ordered_unique e' e
  have dup : Internal₂ (Duplicate i.val) := FO.duplicate i.val
  obtain ⟨X,hx⟩ := A.zf.collect _ B dup.diag tt
  obtain ⟨f,gf,rep⟩ := A.zf.graphOf _ B (FO.duplicate i.val) tt
  refine ⟨X,sb.move ⟨f,⟨⟨gf,?_⟩,?_⟩,?_⟩,?_,hx⟩
  · exact fun t v _ fv => (hx v).2 ⟨t,(rep t v).1 fv⟩
  · intro v vx
    obtain ⟨t,tb,d⟩ := (hx v).1 vx
    exact ⟨t,tb,(rep _ _).2 ⟨tb,d⟩⟩
  · intro t u v tv uv
    obtain ⟨tb,a,s,d,o,hd,e⟩ := (rep t v).1 tv
    obtain ⟨ub,a',s',d',o',hd',e'⟩ := (rep u v).1 uv
    obtain ⟨rfl,rfl⟩ := e.inj e'
    obtain ⟨_,_,_,p1,op⟩ := (h t).1 (sub t tb)
    obtain ⟨_,_,_,p2,oq⟩ := (h u).1 (sub u ub)
    obtain ⟨rfl,rfl⟩ := o.inj op
    obtain ⟨rfl,rfl⟩ := o'.inj oq
    have ss : s = s' := by
      refine A.zf.ext _ _ ?_
      intro l
      by_cases e : l = i.val
      · subst l
        exact iff_of_false (p1.fresh A.zf) (p2.fresh A.zf)
      · exact ⟨fun a => ((hd' l).1 ((hd l).2 (.inl a))).resolve_right e,
          fun a => ((hd l).1 ((hd' l).2 (.inl a))).resolve_right e⟩
    subst s'
    exact A.zf.ordered_unique o o'
  · intro v vu vx
    obtain ⟨t,_,a,s,d,_,hd,e⟩ := (hx v).1 vx
    obtain ⟨_,_,_,p1,op⟩ := (h v).1 vu
    obtain ⟨rfl,rfl⟩ := e.inj op
    exact p1.fresh A.zf ((hd _).2 (.inr rfl))

theorem Tokens.update (h : Tokens R i.val p U) (su : Size U k)
    (loss : Losing U y V) (sv : Size V j)
    (mf : Maps f (i+1).val Y) (eq : PrefixEq p f i.val) (fy : App f i.val y) :
    ∃ W, Tokens R (i+1).val f W ∧ ∃ m : Num A, Size W m ∧ m+j = k+k := by
  obtain ⟨B,hb⟩ := A.zf.diff U V
  obtain ⟨l,sl,kl⟩ := su.diff sv (fun t tv => ((loss t).1 tv).1) hb
  obtain ⟨X,sx,dis,hx⟩ := h.copy sl (fun x xb => ((hb x).1 xb).1)
  obtain ⟨W,hw⟩ := A.zf.union₂ U X
  have si := Num.succ i
  refine ⟨W,?_,k+l,su.union sx dis hw,?_⟩
  · intro t
    rw [hw t]
    constructor
    · rintro (tu|tx)
      · obtain ⟨a,s,ar,hit,o⟩ := (h t).1 tu
        exact ⟨a,s,ar,hit.step si eq,o⟩
      · obtain ⟨v,vb,a,s,d,o,hd,e⟩ := (hx t).1 tx
        obtain ⟨vu,vv⟩ := (hb v).1 vb
        obtain ⟨a',s',ar,hit,o'⟩ := (h v).1 vu
        obtain ⟨rfl,rfl⟩ := o.inj o'
        have ya : y ∈ᵐ a := Classical.byContradiction
          (fun no => vv ((loss v).2 ⟨vu,a,⟨s,o⟩,no⟩))
        refine ⟨a,d,ar,?_,e⟩
        intro x xd
        rcases (hd x).1 xd with xs|rfl
        · exact hit.step si eq x xs
        · exact ⟨si.mem,y,fy,ya⟩
    · rintro ⟨a,s,ar,hit,o⟩
      obtain ⟨d,hd⟩ := A.zf.sep (fun x => x ∈ᵐ i.val) s (by inside)
      have old : HitSubset i.val p a d := by
        intro x xd
        obtain ⟨xs,xi⟩ := (hd x).1 xd
        obtain ⟨_,b,xb,ba⟩ := hit x xs
        exact ⟨xi,b,(eq x xi b).2 xb,ba⟩
      by_cases e : i.val ∈ᵐ s
      · obtain ⟨v,ov⟩ := A.zf.ordered a d
        have vu := (h v).2 ⟨a,d,ar,old,ov⟩
        obtain ⟨_,b,fb,ba⟩ := hit _ e
        obtain rfl := mf.1.unique fy fb
        have nv : ¬ v ∈ᵐ V := by
          intro vv
          obtain ⟨_,a',r,na⟩ := (loss v).1 vv
          obtain rfl := RowOf.unique (t := v) (a := a) ⟨d,ov⟩ r
          exact na ba
        refine .inr ((hx t).2 ⟨v,(hb v).2 ⟨vu,nv⟩,a,d,s,ov,?_,o⟩)
        intro x
        rw [hd x]
        exact ⟨fun xs => ((si x).1 (hit x xs).1).imp_left (fun xi => ⟨xs,xi⟩),
          fun u => u.elim And.left (fun h => h.symm ▸ e)⟩
      · have ds := A.zf.ext d s (fun x => (hd x).trans
          ⟨And.left,fun xs => ⟨xs,((si x).1 (hit x xs).1).resolve_right (fun q => e (q ▸ xs))⟩⟩)
        subst d
        exact .inl ((h t).2 ⟨a,s,ar,old,o⟩)
  · rw [add_assoc,add_comm l,← kl]
end IU844
