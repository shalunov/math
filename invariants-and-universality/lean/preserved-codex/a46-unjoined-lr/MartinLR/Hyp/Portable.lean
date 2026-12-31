import MartinLR.Hyp.Hierarchy
import RR.ModelSpecialize
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Hyp
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {s f : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}

namespace Portable
open IU8114.Finite RR.Internal.Listing RR.Internal.Representation
variable {X : Real M} {p q l : Fn M} {a b c : N M}

/- Strengthen the public YuCertificates and YuCompiler proofs to keep
the *specific* opcode, as in RR.ModelSpecialize.fixed_comp. The stock
existential Coded conclusions do not commute with universal quantification
over the changing lower oracles. The rule lemmas and evaluator are stock. -/
private theorem fix_baseCode {x : Real M} {e : N M} {p : Fn M}
    (z : ∀ t i y, Rule x t e i y ↔ y = p i) : Implements x e p := by
  intro i y; refine ⟨?_,fun g => Finite.insert (empty _) ((z _ _ _).mpr g.symm)⟩
  rintro ⟨t,v,u⟩
  exact ((z _ _ _).mp (v _ _ _ u)).symm

private theorem fix_unary (h : Implements X a p) (g : Fn M) {c : N M}
    (z : ∀ t i y, Rule X t c i y ↔ ∃ v, Row t a i v ∧ y = g v) :
    Implements X c (fun i => g (p i)) := by
  intro i y; refine ⟨?_,?_⟩
  · rintro ⟨t,v,u⟩
    obtain ⟨m,r,d⟩ := (z _ _ _).mp (v _ _ _ u)
    exact (congrArg g (h.read v r)).trans d.symm
  rintro rfl
  obtain ⟨t,v,r⟩ := h.gives i
  exact Finite.insert v ((z _ _ _).mpr ⟨_,r,rfl⟩)

private theorem fix_pair_code (h : Implements X a p) (g : Implements X b q) :
    Implements X (pair a b) (fun i => cp (p i) (q i)) := by
  intro i y; refine ⟨?_,?_⟩
  · rintro ⟨t,v,u⟩
    obtain ⟨m,r,n,d,s⟩ := (rule_pair _ _ _ _ _ _).mp (v _ _ _ u)
    dsimp only
    rw [h.read v r,g.read v d,s]
  rintro rfl
  obtain ⟨t,v,r⟩ := g.gives i
  obtain ⟨s,u,d⟩ := h.gives i
  obtain ⟨_,w,j,k⟩ := merge v u
  exact Finite.insert w ((rule_pair _ _ _ _ _ _).mpr ⟨_,k _ _ _ d,_,j _ _ _ r,rfl⟩)

private theorem fix_branch_code (h : Implements X a p) (g : Implements X b q) (l₀ : Implements X c l) :
    Implements X (Finite.branch a b c) (fun i => if p i = 0 then q i else l i) := by
  intro i y; refine ⟨?_,?_⟩
  · rintro ⟨t,v,u⟩
    obtain ⟨m,r,d⟩ := (rule_branch _ _ _ _ _ _ _).mp (v _ _ _ u)
    dsimp only
    rw [h.read v r]
    by_cases z : m = 0
    · rw [ite_eq_left z] at d ⊢
      exact g.read v d
    rw [ite_eq_right z] at d ⊢
    exact l₀.read v d
  rintro rfl
  dsimp only
  obtain ⟨t,v,r⟩ := h.gives i
  by_cases z : p i = 0
  · obtain ⟨s,u,d⟩ := g.gives i
    obtain ⟨_,w,j,k⟩ := merge v u
    exact Finite.insert w ((rule_branch _ _ _ _ _ _ _).mpr ⟨_,j _ _ _ r,by
      rw [ite_eq_left z,ite_eq_left z]; exact k _ _ _ d⟩)
  obtain ⟨s,u,d⟩ := l₀.gives i
  obtain ⟨_,w,j,k⟩ := merge v u
  exact Finite.insert w ((rule_branch _ _ _ _ _ _ _).mpr ⟨_,j _ _ _ r,by
    rw [ite_eq_right z,ite_eq_right z]; exact k _ _ _ d⟩)

private theorem fix_search_code (h : Implements X a p)
    (d : ∀ i, p (cp i (q i)) = 0 ∧ ∀ j, j < q i → p (cp i j) ≠ 0) :
    Implements X (search a) q := by
  intro i y; refine ⟨?_,?_⟩
  · rintro ⟨t,v,r⟩
    obtain ⟨z,g⟩ := (rule_search _ _ _ _ _).mp (v _ _ _ r)
    apply anti ((total _ _).resolve_right (fun e => (d i).2 y e (h.read v z)))
    apply (total _ _).resolve_right
    intro u
    obtain ⟨_,p,l⟩ := g (q i) u
    exact l ((h.read v p).symm.trans (d i).1)
  rintro rfl
  obtain ⟨t,v,r⟩ := search_rows h (S (q i)) i
  apply Finite.insert v
  apply (rule_search _ _ _ _ _).mpr
  obtain ⟨y,g⟩ := r (q i) (next _)
  have z := (h.read v g).symm.trans (d i).1
  refine ⟨z ▸ g,fun j e => ?_⟩
  obtain ⟨u,f⟩ := r j (trans e (next _))
  exact ⟨u,f,fun w => (d i).2 j e ((h.read v f).trans w)⟩

private theorem fix_rec_code (h : Implements X a p) (g : Implements X b q)
    (u : Inside (recValue p q)) (v : Inside q) :
    Implements X (prec a b) (recValue p q) := by
  let f := recValue p q
  have step (i : N M) : Step (M:=M) (fun j z => q (cp (lo i) (cp j z))) :=
    fun j z => (FnV.fixed v).call ((Num.const _).cp (j.cp z))
  have correct (n : N M) :
      ∀ i, hi i = n → ∀ y, Out X (prec a b) i y ↔ f i = y := by
    apply D.ind (r:=fun n => ∀ i, hi i = n → ∀ y, Out X (prec a b) i y ↔ f i = y) _ _ _ n
    · apply D.allN
      let i := Num.norm (V.last (base M))
      apply D.imp (i.hi.eq (Num.norm (V.root M)).up)
      apply D.allN
      let y := Num.norm (V.last (base M).up)
      exact (outD X (Num.const _) i.up y).iff (((FnV.fixed u).call i.up).eq y)
    · intro i e y
      have w : f i = p (lo i) := by unfold f recValue; rw [e,iter_zero _ (step i)]
      rw [w]
      constructor
      · rintro ⟨t,d,c⟩
        have m := (rule_prec _ _ _ _ _ _).mp (d _ _ _ c)
        rw [ite_eq_left e] at m
        exact h.read d m
      rintro rfl
      obtain ⟨t,d,c⟩ := h.gives (lo i)
      exact Finite.insert d ((rule_prec _ _ _ _ _ _).mpr (by rw [ite_eq_left e]; exact c))
    intro j ih i e y
    let z := cp (lo i) j
    have hz := ih z (hi_cp _ _)
    have w : f i = q (cp (lo i) (cp j (f z))) := by
      unfold f recValue z
      simp only [e,lo_cp,hi_cp]
      rw [iter_succ _ (step i)]
    have r (t y : N M) : Rule X t (prec a b) i y ↔
        ∃ m, Row t (prec a b) z m ∧ Row t b (cp (lo i) (cp j m)) y := by
      rw [rule_prec,e,ite_eq_right (sn _),pred_s]
    constructor
    · rintro ⟨t,d,c⟩
      obtain ⟨m,y₁,y₂⟩ := (r t y).mp (d _ _ _ c)
      rw [w,(hz m).mp ⟨t,d,y₁⟩]
      exact g.read d y₂
    rintro rfl
    rw [w]
    obtain ⟨t,d,c⟩ := (hz _).mpr rfl
    obtain ⟨s,k,l⟩ := g.gives (cp (lo i) (cp j (f z)))
    obtain ⟨_,a',b',c'⟩ := merge d k
    exact Finite.insert a' ((r _ _).mpr ⟨_,b' _ _ _ c,c' _ _ _ l⟩)
  exact fun i => correct _ i rfl


def Stable (y : Real M) (p : Fn M) := ∃ e, ∀ z : Real M, Implements (join y z) e p

theorem stableD {G : Γ → Fn M} (y : Real M) (u : FnV A G) :
    D A (fun z => Stable y (G z)) := by
  apply D.exN; apply D.allR; apply D.allN; apply D.allN
  let e := (Num.norm (V.last A)).up.up.up
  let z := (RV.view (V.last A.up)).up.up
  let i := (Num.norm (V.last A.up.up)).up
  let j := Num.norm (V.last A.up.up.up)
  exact (Program.evalD ((RV.const y).join z) e i j).iff ((u.up.up.up.up.call i).eq j)

theorem stableSet (y : Real M) : ∃ W, ∀ f, Table W f ↔ Inside f ∧ Stable y f := by
  obtain ⟨W,u⟩ := sep (M.power (M.power (M.power M.omega)))
    (p:=fun z => Stable y (val M z)) (stableD y (FnV.rd (V.root _)))
  refine ⟨W,fun f => ⟨?_,?_⟩⟩
  · rintro ⟨z,m,g⟩
    exact ⟨⟨z,g⟩,g.fun_eq ▸ ((u z).mp m).2⟩
  rintro ⟨⟨z,g⟩,p⟩
  exact ⟨z,(u z).mpr ⟨graph_bound g,by rwa [g.fun_eq]⟩,g⟩

theorem stable_of (a : Stable y f) (h : Computes f p) : Stable y p := by
  obtain ⟨W,w⟩ := stableSet y
  have c : Closed f W := by
    intro t u m
    apply (w t).mpr
    refine ⟨u,?_⟩
    rcases m with rfl|rfl|⟨v,rfl⟩|⟨f,fW,r⟩|⟨f,g,fW,gW,r⟩|⟨f,g,l,fW,gW,lW,rfl⟩
    · exact a
    · exact ⟨arg M,fun z => fix_baseCode (rule_arg _)⟩
    · exact ⟨Finite.const v,fun z => fix_baseCode (fun t => rule_const _ t v)⟩
    · obtain ⟨e,d⟩ := ((w _).mp fW).2
      rcases r with rfl|rfl|rfl|r
      · exact ⟨incr e,fun z => fix_unary (d z) S (fun t => rule_incr _ t e)⟩
      · exact ⟨projL e,fun z => fix_unary (d z) lo (fun t => rule_projL _ t e)⟩
      · exact ⟨projR e,fun z => fix_unary (d z) hi (fun t => rule_projR _ t e)⟩
      exact ⟨search e,fun z => fix_search_code (d z) r⟩
    · obtain ⟨_,s,d⟩ := (w _).mp fW
      obtain ⟨v,t,e⟩ := (w _).mp gW
      rcases r with rfl|rfl|rfl
      · exact ⟨Finite.comp s t,fun z => fixed_comp (d z) (e z)⟩
      · exact ⟨pair s t,fun z => fix_pair_code (d z) (e z)⟩
      exact ⟨prec s t,fun z => fix_rec_code (d z) (e z) u v⟩
    obtain ⟨_,s,d⟩ := (w _).mp fW
    obtain ⟨_,t,e⟩ := (w _).mp gW
    obtain ⟨_,v,b⟩ := (w _).mp lW
    exact ⟨Finite.branch s t v,fun z => fix_branch_code (d z) (e z) (b z)⟩
  exact ((w _).mp (h.2 W c)).2

theorem pure (y : Real M) (h : Computes (Null M) p) : Stable y p := by
  apply stable_of _ h
  exact ⟨Finite.const 0,fun z => fix_baseCode (fun t i j => by
    rw [rule_const]; exact Iff.of_eq (congrArg (fun k => j = k) (zero_bit M i).symm))⟩

theorem compile (h : Computes (bit y) p) : Stable y p := by
  apply stable_of _ h
  obtain ⟨e,d⟩ := pure y (p:=ev) (Computes.ident.add Computes.ident)
  refine ⟨Finite.comp (ask M) e,fun z => ?_⟩
  have a : Implements (join y z) (ask M) (bit (join y z)) := fix_baseCode (rule_ask _)
  have b : (fun i => bit (join y z) (ev i)) = bit y :=
    funext fun i => (join_spec _ _ i).1
  exact b ▸ fixed_comp a (d z)

/-- A single internal index works for all lower columns, while the left
tape is fixed. -/
def U (y : Real M) (g : Real M → Fn M) :=
  (∀ z, Computes (bit (join y z)) (g z)) ∧ ∃ e, ∀ z, Implements (join y z) e (g z)

variable {G H R : Real M → Fn M}

theorem fixed (h : Computes (bit y) p) : U y (fun _ => p) :=
  ⟨fun _ => Computes.trans (join_l _ _) h,compile h⟩

theorem U.pair (h : U y G) (q : U y H) : U y (fun z i => cp (G z i) (H z i)) := by
  obtain ⟨a,v⟩ := h.2
  obtain ⟨b,w⟩ := q.2
  exact ⟨fun z => (h.1 z).pair (q.1 z),Finite.pair a b,fun z => fix_pair_code (v z) (w z)⟩

theorem U.ap (h : U y G) (q : U y H) : U y (fun z i => G z (H z i)) := by
  obtain ⟨a,v⟩ := h.2
  obtain ⟨b,w⟩ := q.2
  exact ⟨fun z => (h.1 z).ap (q.1 z),Finite.comp a b,fun z => fixed_comp (v z) (w z)⟩

theorem U.cong (h : U y G) (e : ∀ z i, G z i = H z i) : U y H :=
  (show G = H from funext fun z => funext (e z)) ▸ h

theorem U.prim (h : U y G) (q : U y H) : U y (fun z => recValue (G z) (H z)) := by
  obtain ⟨a,v⟩ := h.2
  obtain ⟨b,w⟩ := q.2
  have d (z) := (h.1 z).prim (q.1 z)
  exact ⟨d,prec a b,fun z => fix_rec_code (v z) (w z) (d z).1 (q.1 z).1⟩

open Computes in
theorem U.tab {r : Real M → N M → Fn M} (d : Computes (bit y) f)
    (g : U y (fun z i => r z (lo i) (hi i))) :
    U y (fun z i => IU823FO.tab (f i) (r z i)) := by
  apply (fixed d).pair
  have p : U y (fun z i => r z (lo i) (lo (hi i))) :=
    (g.ap (fixed (ident.left.pair ident.right.left))).cong
      (by intro z i; simp only [lo_cp,hi_cp])
  apply (((fixed (kon 0)).prim (p.pair (fixed ident.right.right))).ap
    (fixed (ident.pair d))).cong
  intro z i
  simp only [recValue,lo_cp,hi_cp,stack]

open Computes in
theorem read (a b c : Fn M) (h : Computes (bit y) a) (k : Computes (bit y) b)
    (l : Computes (bit y) c) :
    U y (fun z i => if a i = 0 then b i else bit z (c i)) := by
  have t : U y (fun z => bit (join y z)) :=
    ⟨fun _ => Computes.self (bitIn _),ask M,fun _ => fix_baseCode (rule_ask _)⟩
  have r : U y (fun z i => bit z (c i)) :=
    (t.ap (fixed (l.add l).succ)).cong (fun z i => (join_spec y z _).2)
  obtain ⟨e,u⟩ := compile h
  obtain ⟨v,w⟩ := compile k
  obtain ⟨m,n⟩ := r.2
  exact ⟨fun z => ((fixed h).1 z).ifz ((fixed k).1 z) (r.1 z),Finite.branch e v m,
    fun z => fix_branch_code (u z) (w z) (n z)⟩

end Portable
end MartinLR.Hyp
