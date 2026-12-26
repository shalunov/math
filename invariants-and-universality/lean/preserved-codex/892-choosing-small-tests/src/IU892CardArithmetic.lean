import IU892FiniteMaps
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section
namespace IU892Transfer
universe u
section
open IU823FO
variable {M : Model.{u}}
def times (a b : N M) := iter 0 (fun _ t => plus t b) a
theorem times_step (b : N M) : Step (fun _ t => plus t b) := fun _ h => h.add (Num.const b)
theorem time_zero (b : N M) : times 0 b = 0 := iter_zero _ (times_step b)
theorem time_succ (a b : N M) : times (S a) b = plus (times a b) b := iter_succ _ (times_step b) _
theorem timesD {Γ : Type u} {A : Ctx M Γ} {a b : Γ → N M} (p : Num A a) (q : Num A b) :
    Num A (fun v => times (a v) (b v)) :=
  Num.iter (s:=fun v _ t => plus t (b v)) (Num.const 0) p ((Num.norm (V.last _)).add q.up.up)
end
open IU.SmallTests IU.SmallTests.DMeasure
open IU823FO (N S Inside plus)
variable {X : Type u} [L.Structure X] {w c d f g a b e k x y z s H i j n m t : X}
variable (Z : ZF X) (hw : Omega w)
local notation "B" => native Z hw

theorem graph_ind {F : N B → N B} (h : Inside F)
    (P : Env2 X → Prop) (p : D P)
    (z : P (put (0 : N B).v (F 0).v))
    (s : ∀ i : N B, P (put i.v (F i).v) → P (put (S i).v (F (S i)).v))
    (n : N B) : P (put n.v (F n).v) := by
  have g := graph_map Z hw h.graph
  let R (v : Env X) := ∀ u : X, Get (v (param (IU823FO.graphOf F))) (v arg) u →
    P (Sum.elim v (fun _ => u))
  have dR : D R := by
    unfold R
    apply D.all
    apply D.imp
    · apply D.Get
    · have eq : (fun v : Env2 X => P (Sum.elim (v ∘ Sum.inl) (fun _ => v (.inr ())))) = P := by
        funext v
        exact congrArg P (funext fun i => by cases i <;> rfl)
      rw [eq]
      exact p
  refine hw.induct Z R dR ?_ ?_ _ n.ok _ (graph_at Z hw h.graph n)
  · intro i hi
    have t := Z.uniqEmpty hi (zero_empty Z hw)
    subst i
    intro y e
    change P (put (0 : N B).v y)
    rw [g.single e (graph_at Z hw h.graph 0)]
    exact z
  · intro i j hi hj ih
    let k : N B := ⟨i,hi⟩
    have eq : j = (S k).v := BM.succ_eq Z hj (canonicalSucc Z w i)
    subst j
    intro u e
    change P (put (S k).v u)
    rw [g.single e (graph_at Z hw h.graph (S k))]
    exact s k (ih _ (graph_at Z hw h.graph k))

theorem cards_add (m n : N B) (ha : CardAs m.v a) (hb : CardAs n.v b)
    (d : DisjointIn a b) (e : JoinSet s a b) : CardAs (plus m n).v s := by
  have f : Inside (plus m) := IU823FO.graph_exists
    ((IU823FO.Num.const m).add (IU823FO.Num.norm (IU823FO.V.root _)))
  refine graph_ind Z hw f (fun v => ∀ r t, CardAs (v fstV) r → DisjointIn (v (par a)) r →
    JoinSet t (v (par a)) r → CardAs (v sndV) t)
    (by apply D.all; apply D.all; apply D.imp; apply D.CardAs; apply D.imp; apply D.DisjointIn
        apply D.imp; apply D.JoinSet; apply D.CardAs) ?_ ?_ n b s hb d e
  · intro r t hr _ ht
    change JoinSet t a r at ht
    have empty := card_empty (zero_empty Z hw) hr
    have eq : t = a := Z.ext fun x => (ht x).trans
      ⟨fun h => h.resolve_right (empty x),Or.inl⟩
    change CardAs (plus m 0).v t
    rwa [IU823FO.p0,eq]
  · intro i ih r t hr hd ht
    change JoinSet t a r at ht
    change CardAs (plus m (S i)).v t
    rw [IU823FO.ps]
    obtain ⟨u,x,hu,nx,l⟩ := card_peel Z (canonicalSucc Z w i.v) hr
    obtain ⟨v,hv⟩ := Z.join a u
    have cv := ih u v hu (fun y h h' => hd y h ((l _).mpr (.inl h'))) hv
    refine Avoid.append_card Z cv (canonicalSucc Z w _) (i:=x) ?_ ?_
    · intro h
      exact ((hv x).mp h).elim (fun p => hd x p ((l x).mpr (.inr rfl))) nx
    · intro y
      rw [ht y,l y,hv y,or_assoc]

theorem cards_times (m n : N B) (ha : CardAs m.v a) (hb : CardAs n.v b)
    (p : ProductOf s a b) : CardAs (times m n).v s := by
  have f : Inside (fun j => times j n) := IU823FO.graph_exists
    (timesD (IU823FO.Num.norm (IU823FO.V.root _)) (IU823FO.Num.const n))
  refine graph_ind Z hw f (fun v => ∀ r t, CardAs (v fstV) r →
    ProductOf t r (v (par b)) → CardAs (v sndV) t)
    (by apply D.all; apply D.all; apply D.imp; apply D.CardAs; apply D.imp; apply D.ProductOf
        apply D.CardAs) ?_ ?_ m a s ha p
  · intro r t hr ht
    change CardAs (times 0 n).v t
    rw [time_zero]
    refine empty_card (zero_empty Z hw) ?_
    intro x hx
    obtain ⟨y,_,hy,_⟩ := (ht x).mp hx
    exact card_empty (zero_empty Z hw) hr y hy
  · intro i ih r t hr ht
    change CardAs (times (S i) n).v t
    rw [time_succ]
    obtain ⟨u,x,hu,nx,l⟩ := card_peel Z (canonicalSucc Z w i.v) hr
    obtain ⟨q,hq⟩ := Z.sing x
    obtain ⟨v,hv⟩ := Z.product u b
    obtain ⟨y,hy⟩ := Z.product q b
    refine cards_add Z hw _ _ (ih u v hu hv) (row_card Z hq hb hy) ?_ ?_
    · intro z h k
      obtain ⟨j,_,hj,_,e⟩ := (hv z).mp h
      obtain ⟨j',_,hj',_,e'⟩ := (hy z).mp k
      exact nx (((e.inj e').1.trans ((hq _).mp hj')) ▸ hj)
    · intro z
      constructor
      · intro h
        obtain ⟨j,k,hj,hk,e⟩ := (ht z).mp h
        exact ((l j).mp hj).imp (fun h' => hv.get h' hk e)
          (fun h' => hy.get ((hq _).mpr h') hk e)
      · rintro (h|h)
        · obtain ⟨j,k,hj,hk,e⟩ := (hv z).mp h
          exact ht.get ((l j).mpr (.inl hj)) hk e
        · obtain ⟨j,k,hj,hk,e⟩ := (hy z).mp h
          exact ht.get ((l j).mpr (.inr ((hq _).mp hj))) hk e

#print axioms cards_times
end IU892Transfer
