import B2MoveCutInside
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

def moveAppearance (V : ZFCModel.{0}) (F x i : V.obj) :=
  ∃ Y, V.atPair F i Y ∧ V.mem x Y

def moveLeast (V : ZFCModel.{0}) (F x i : V.obj) :=
  moveAppearance V F x i ∧ ∀ j, V.mem j i → ¬ moveAppearance V F x j

theorem moveLeast.below (l : moveLeast V f x a) (oa : V.Ordinal a) (ob : V.Ordinal b)
    (m : moveAppearance V f x b) : a = b ∨ V.mem a b := by
  rcases sharp_ordinal_trichotomy oa ob with e|e|e
  · exact .inl e
  · exact .inr e
  exact (l.2 _ e m).elim

theorem moveLeast.exists (o : V.Ordinal α) (h : ∃ i, V.mem i α ∧ moveAppearance V f x i) :
    ∃! i, V.mem i α ∧ moveLeast V f x i := by
  obtain ⟨K,m⟩ := V.cut α (push f (V.env x))
    (fun s => moveAppearance V (s 1) (s 2) (s 0)) (by unfold moveAppearance; int16410)
  obtain ⟨i,a,b⟩ := h
  obtain ⟨j,d,k⟩ := V.laws.foundation K (nonempty_set ((m i).mpr ⟨a,b⟩))
  obtain ⟨r,w⟩ := (m _).mp d
  have l : moveLeast V f x j := ⟨w,fun u e z => k u e ((m _).mpr ⟨o.1 _ r _ e,z⟩)⟩
  refine ⟨j,⟨r,l⟩,?_⟩
  rintro y ⟨q,g⟩
  exact (g.below (ord_mem o q) (ord_mem o r) l.1).elim id (fun e => (l.2 _ e g.1).elim)

theorem moveLeast.lower (o : V.Ordinal α) (h : relativeHistory V (sharpMarkedDefBase V B) α f)
    (aα : V.mem a α) (bα : V.mem b α) (p : moveLeast V f x a)
    (q : moveLeast V f y b) (m : V.mem y x) : V.mem b a := by
  obtain ⟨_,_,rfl,d,rows⟩ := h
  obtain ⟨⟨Z,r,xZ⟩,least⟩ := p
  have rule := rows a Z r
  by_cases e : ∃ j, V.mem j a ∧ a = V.succ j
  · obtain ⟨j,ja,aj⟩ := e
    have jα := o.1 _ aα _ ja
    have t := (d.2 _ ((V.mem_succ _ _).mpr (.inl jα))).2
    have k := sharp_marked_def_base_only_subsets (rule.1 _ _ ja aj t) _ xZ _ m
    rcases q.below (ord_mem o bα) (ord_mem o jα) ⟨_,t,k⟩ with rfl|bj
    · exact ja
    exact (ord_mem o aα).1 _ ja _ bj
  obtain ⟨j,Y,ja,jY,xY⟩ := (rule.2 e _).mp xZ
  exact (least _ ja ⟨Y,jY,xY⟩).elim

end IU13B2.Dyadic.InternalTree.Loom
