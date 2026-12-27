import PermJoinPlacement
import PermJoinProduct
import PermJoinSection
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
open IU16410 Classical
noncomputable section
universe u
namespace IU874.PermJoin
variable {M : Sets.{u}} (z : ZF M)
variable {C I J a b G H U K L δ F Q X Y P W R S Z E d f : M.obj}
variable {x y g h q r w o p t : M.obj}

variable {V₀ T k X₀ P₀ Z' bL : M.obj}

include z
/-- An arbitrary actual quotient witness pulled back to ordered tuples, with the
same outer quantifier. The image identity is on the full internal power set. -/
theorem ordered_product (hi : finite M I) (ag : action M C I a G)
    (ord : Ordered M C d I a T P₀) (hx : law M C d I a G X P)
    (red' : prodRK M Y W S V₀ X P) :
    ∃ k T' f, M.Map k T X ∧ (∀ x, M.mem x T → M.mem x (M.app k x)) ∧
      product M S T T' ∧ M.Map f T' Y ∧
      (∀ s, M.mem s S → ∀ x, M.mem x T → ∀ y, M.mem y T → M.app k x = M.app k y →
        M.app f (M.ordered s x) = M.app f (M.ordered s y)) ∧
      ∀ B, M.sub B Y → (M.mem B W ↔
        Large M S V₀ (fun s => Large M T P₀ (fun x => M.mem (M.app f (M.ordered s x)) B))) := by
  obtain ⟨k,km,u⟩ := ordered_projection z (z.kfinite hi) ag hx.1 ord.1
  have im := ordered_image z hi ag ord hx km u
  obtain ⟨T₁,g,t,gm,v⟩ := red'
  obtain ⟨T',tt⟩ := z.prod_exists S T
  let B := Link.carrier z
  let r (x y) := ∃ s p q, x = M.ordered s p ∧ M.atPair k p q ∧ y = M.ordered s q
  have dr : IU823FO.D (IU823FO.base B).up (fun a => r a.1 a.2) := by
    unfold r IU16410.Sets.atPair
    fo
  have eq (s p v) (h : r (M.ordered s p) v) : v = M.ordered s (M.app k p) := by
    obtain ⟨_,_,_,a',b',c'⟩ := h
    obtain ⟨rfl,rfl⟩ := z.orderedEq a'
    rw [z.app_eq km b']
    exact c'
  obtain ⟨j,jm,e⟩ := unique_graph z (X:=T') (Y:=T₁) dr (by
    intro w n
    obtain ⟨s,p,m,m',rfl⟩ := (tt _).mp n
    exact ⟨_,(t _).mpr ⟨s,_,m,(km.2 _ m').1,rfl⟩,s,p,_,rfl,(km.2 _ m').2,rfl⟩)
    (by
      intro w h y _ a' w' _ b'
      obtain ⟨s,p,_,_,rfl⟩ := (tt _).mp h
      exact (eq _ _ _ b').trans (eq _ _ _ a').symm)
  obtain ⟨f,fm,h⟩ := z.compose jm gm
  have ev (s) (m : M.mem s S) (x) (n : M.mem x T) :
      M.app f (M.ordered s x) = M.app g (M.ordered s (M.app k x)) := by
    have p := (tt _).mpr ⟨s,x,m,n,rfl⟩
    rw [h _ p,eq _ _ _ (e _ p)]
  refine ⟨k,T',f,km,u,tt,fm,?_,?_⟩
  · intro s m x n y n' a'
    rw [ev s m x n,ev s m y n',a']
  intro D sub
  refine (v D sub).trans (ZF.large_congr ?_)
  intro s m
  obtain ⟨A,_,a'⟩ := z.preimage gm D
  obtain ⟨E,se,e'⟩ := z.fiber X A s
  have set (x) (n : M.mem x X) := (e' x n).trans (a' _ ((t _).mpr ⟨s,x,m,n,rfl⟩))
  refine (z.large_iff hx.2.1 se _ set).symm.trans
    ((im E).trans ((and_iff_right se).trans (ZF.large_congr ?_)))
  intro x n
  rw [ev s m x n]
  exact set _ (km.2 _ n).1

/-- If the desired reduction fails with a legal diagram and old reduction,
one actual target-full internal event must fail the nested completion test.
This conclusion has no measure-comparison premise. -/
theorem fresh_obstruction (hc : maps M M.omega M.two C) (dd : doubling M d)
    (ml : MachineLaws M C d) (cr : CodesRed M C Z')
    (hi : finite M I) (hj : finite M J)
    (ag : action M C I a G) (ah : action M C J b H)
    (dg : Diagram M I J G H U K L δ) (ind : Induced M H K L F)
    (legal : ∀ i, M.mem i U → red M (M.app a i) (M.app b (M.app δ i)))
    (hx : law M C d I a G X P) (hq : law M C d L bL F Q R)
    (hy : law M C d J b H Y W) (old : rk M Q R S V₀)
    (fail : ¬ prodRK M Y W S V₀ X P) :
    (∀ x r y, Together M C b U K L δ x r y → ∀ i, M.mem i U →
      ∀ w, M.mem w (M.app y (M.app δ i)) → red M (M.app a i) w) ∧
    ∃ A, M.sub A Y ∧ FullImage M C d J b A ∧ ¬ Iterated M C d I J a b bL U K L δ A := by
  constructor
  · intro x r y t i m w n
    have k' := (dg.fn.2 _ m).1
    have upper := ((t.1 _ k' _).mp n).1
    exact ml.trans (ag.1.2 _ (dg.sub _ m)).1 (ah.1.2 _ (dg.marked _ k')).1
      upper.1 (legal i m) upper.2.1
  obtain ⟨_,_,_,W',_,_,_,_,hw,h,_,test,_⟩ :=
    joined_image z hc dd ml cr hi hj ag ah dg ind hx hq hy.1 old
  apply Classical.byContradiction
  intro no
  have eq : W = W' := by
    apply uf_equal z hy.2.1 hw
    intro A s m
    apply (test A s).mpr
    exact Classical.byContradiction fun n =>
      no ⟨A,s,((ZF.law_iff.mp hy).2.2 A s).mp m,n⟩
  exact fail (eq.symm ▸ h)
end IU874.PermJoin
