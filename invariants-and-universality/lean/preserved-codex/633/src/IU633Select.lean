import IU633Pieces
open IU16410 IU823FO IU823FO.Machine Classical
noncomputable section
namespace IU633FO
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {K F U Q A P d e g : M.obj}
set_option maxHeartbeats 1900000
set_option maxRecDepth 3500

def selectPair (d e g : M.obj) (n j : N M) := pick 0 (Smallest (GoodPair d e g n j))
theorem pairDef {i j : Γ → N M} (d e g : M.obj) (a : Num C i) (b : Num C j) :
    Num C (fun t => selectPair d e g (i t) (j t)) := by
  unfold selectPair
  apply Num.pick
  unfold Smallest GoodPair
  repeat' first | with_reducible apply embedsDef | with_reducible apply pieceDef |
    with_reducible apply Num.lo | fo1

def nxt (d e g : M.obj) (n j : N M) := lo (selectPair d e g n j)
def idx (d e g : M.obj) := iter 0 (nxt (M:=M) d e g)
def sel (d e g : M.obj) (n : N M) := selectPair d e g n (idx d e g n)
def keep (M : Model.{u}) (d e g K : M.obj) := cutSet M K
  (fun x => ∃ n : N M, M.mem x (piece M d e (sel d e g n)))

theorem nxtStep (d e g : M.obj) : Step (nxt (M:=M) d e g) :=
  fun i j => (pairDef d e g i j).lo
theorem idxDef {i : Γ → N M} (d e g : M.obj) (a : Num C i) :
    Num C (fun t => idx d e g (i t)) :=
  Num.iter (s:=fun _ => nxt d e g) (Num.const _) a
    (nxtStep d e g (Num.norm (V.last _).up) (Num.norm (V.last _)))
theorem selDef {i : Γ → N M} (d e g : M.obj) (a : Num C i) :
    Num C (fun t => sel d e g (i t)) := pairDef d e g a (idxDef d e g a)
theorem keep_mem (d e g K x : M.obj) :
    M.mem x (keep M d e g K) ↔ M.mem x K ∧
      ∃ n : N M, M.mem x (piece M d e (sel d e g n)) := by
  unfold keep
  apply cut_mem
  apply D.exN
  exact (V.root M).up.mem (pieceDef d e (selDef d e g (Num.norm (V.last _))))
theorem stepEq (d e g : M.obj) (n : N M) :
    idx d e g (S n) = lo (sel d e g n) := iter_succ _ (nxtStep _ _ _) _

namespace Cover
variable (c : Cover M Q K A F U P d e g)
include c

theorem selected (n : N M) : GoodPair d e g n (idx d e g n) (sel d e g n) := by
  obtain ⟨z,h⟩ := least (P:=GoodPair d e g n (idx d e g n)) (by
    unfold GoodPair
    repeat' first | with_reducible apply embedsDef | with_reducible apply pieceDef |
      with_reducible apply Num.lo | fo1) (c.large n _)
  unfold sel selectPair
  rw [pick_spec h (fun _ t => t.eq h)]
  exact h.1

theorem inc (n : N M) : idx d e g n < idx d e g (S n) := by
  rw [stepEq]; exact (c.selected n).1
theorem leIndex {i j : N M} (l : i ≤ j) : idx d e g i ≤ idx d e g j := by
  apply D.ind (r:=fun n => i ≤ n → idx d e g i ≤ idx d e g n) _ _ _ j l
  · apply D.imp; · fo
    exact Num.le (Num.const _) (idxDef _ _ _ (Num.norm (V.root _)))
  · intro a; rw [anti a (zle _)]; exact refl _
  · intro n ih t
    rcases t with rfl|h
    · exact refl _
    · exact .inr (llt (ih (ltS.mp h)) (c.inc n))
theorem uniqueIndex {i j : N M} (l : lo (sel d e g i) = lo (sel d e g j)) : i = j := by
  rw [← stepEq,← stepEq] at l
  exact anti ((total _ _).resolve_right fun h =>
    nlt (ll (c.leIndex (Sle.mpr h)) (refl _)) (l ▸ c.inc i))
    ((total _ _).resolve_right fun h => nlt (c.leIndex (Sle.mpr h)) (l.symm ▸ c.inc j))

theorem fullKeep : (model M).full K (keep M d e g K) := by
  apply Classical.byContradiction
  intro t
  obtain ⟨b,hb,j⟩ := c.card.size _ (fun _ x => ((keep_mem _ _ _ _ _).mp x).1) t
  obtain ⟨i,v,s,h⟩ := c.cofinal b hb
  obtain ⟨x,y,eq,hx,hy⟩ := (cart_spec (M:=M) _ _ _).mp (c.seq.1 _ s)
  obtain ⟨rfl,rfl⟩ := op_inj (M:=M) eq
  let n : N M := ⟨i,hx⟩
  have ee : read M g n.v = v := c.seq.2.1 (read_mem (M:=M) c.seq n.ok).2 s
  apply (c.selected n).2
  rw [ee]
  obtain ⟨f,hf⟩ := j
  have w {t} (ht : M.mem t (piece M d e (sel d e g n))) :=
    (keep_mem d e g K t).mpr ⟨c.sub _ _ ht,n,ht⟩
  exact ⟨f,fun x hx => ⟨(c.card.ord.1 _ hy).2 _ h _ (hf _ (w hx)).1,
    fun y hy => (hf x (w hx)).2 y (w hy)⟩⟩

theorem retained : (model M).retained Q K A P (keep M d e g K) := by
  refine ⟨c.fullKeep,?_⟩
  rintro I hI ⟨t,ht,ti⟩
  have link {x} (hx : M.mem x I) (n : N M) (h : M.mem x (piece M d e (sel d e g n))) :
      M.mem (M.ordered I (lo (sel d e g n)).v) d := by
    obtain ⟨J,_,_,uniq⟩ := c.part.2.2 _ (c.sub _ _ h)
    obtain ⟨p,r,_⟩ := c.hit h
    rw [uniq _ p ((piece_mem _ _ _ _).mp h).1] at r
    rw [uniq _ hI hx]; exact r
  obtain ⟨_,n,m⟩ := (keep_mem _ _ _ _ _).mp ht
  obtain ⟨R,hr⟩ := (tagsOf_mem c.fam _).mp (c.hit m).2.2
  obtain ⟨v,_,s⟩ := rect c.fam hr
  refine ⟨R,v,?_⟩
  intro q x hq hx xi
  obtain ⟨_,j,u⟩ := (keep_mem _ _ _ _ _).mp hx
  have l := c.uniqueIndex (N.ext (c.index.1.2.1 (link xi j u) (link ti n m)))
  subst j
  exact s _ ((cart_spec (M:=M) _ _ _).mpr ⟨_,_,rfl,hq,((piece_mem _ _ _ _).mp u).2⟩)

end Cover
end IU633FO
