import InternalDouchaCutLaws16410

/-! Doucha's mixed edge through a common base, as a genuine set-model
cut graph. The original cuts may be pseudometric (and need not be rational
valued). There is no free product, completion or universal host here. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

def Witness (M : ZFCModel.{0}) (A d e f g x y : M.obj) (q : Radius M) : Prop :=
  ∃ c, M.mem c A ∧ ∃ a b u : Radius M,
    a.sum b u ∧ u.le q ∧ a.small d x (M.app f c) ∧ b.small e (M.app g c) y

private def RawBudget (M : ZFCModel.{0}) (w z o d e f g c x y n k : M.obj) : Prop :=
  ∃ l r a b a' b' u v, M.atPair f c l ∧ M.atPair g c r ∧
    IsRadius M w z a b ∧ IsRadius M w z a' b' ∧ IsRadius M w z u v ∧
    Add M z o a b a' b' u v ∧ Compare M u v n k ∧
    CutTest M d x l a b ∧ CutTest M e r y a' b'

private theorem dRawBudget (M : ZFCModel.{0}) (w z o d e f g c x y n k : Nat) :
    M.D (fun s => RawBudget M (s w) (s z) (s o) (s d) (s e) (s f) (s g) (s c)
      (s x) (s y) (s n) (s k)) := by
  unfold RawBudget
  iterate 8 apply D.some
  exact (D.atPair M (f+8) (c+8) 7).both ((D.atPair M (g+8) (c+8) 6).both
    ((dIsRadius M (w+8) (z+8) 5 4).both ((dIsRadius M (w+8) (z+8) 3 2).both
    ((dIsRadius M (w+8) (z+8) 1 0).both ((dAdd M (z+8) (o+8) 5 4 3 2 1 0).both
    ((dCompare M 1 0 (n+8) (k+8)).both ((dCutTest M (d+8) (x+8) 7 5 4).both
    (dCutTest M (e+8) 6 (y+8) 3 2))))))))

private def RawEdge (M : ZFCModel.{0}) (A d e f g w z o p q : M.obj) : Prop :=
  ∃ x y n k c, p = M.ordered x y ∧ q = M.ordered n k ∧ M.mem c A ∧
    RawBudget M w z o d e f g c x y n k

private theorem dRawEdge (M : ZFCModel.{0}) (A d e f g w z o p q : Nat) :
    M.D (fun s => RawEdge M (s A) (s d) (s e) (s f) (s g) (s w) (s z) (s o) (s p) (s q)) := by
  unfold RawEdge
  iterate 5 apply D.some
  exact (D.orderedEq M (p+5) 4 3).both ((D.orderedEq M (q+5) 2 1).both
    ((D.atom M 0 (A+5)).both (dRawBudget M (w+5) (z+5) (o+5) (d+5) (e+5)
      (f+5) (g+5) 0 4 3 2 1)))

/-- The actual graph over products of model objects, not a Lean-only
predicate on external points. No mathematical metric law is needed to code it. -/
theorem mixed_graph {A L R d e f g : M.obj}
    (jL : M.Map f A L) (jR : M.Map g A R) :
    ∃ P Q B, M.Product L R P ∧ M.Product M.omega M.omega Q ∧
      (∀ b, M.mem b B → ∃ p q, M.mem p P ∧ M.mem q Q ∧ b = M.ordered p q) ∧
      ∀ x y, M.mem x L → M.mem y R → ∀ q : Radius M,
        q.small B x y ↔ Witness M A d e f g x y q := by
  obtain ⟨P,hP⟩ := M.cartesian L R
  obtain ⟨Q,hQ⟩ := M.cartesian M.omega M.omega
  obtain ⟨B,rel⟩ := M.relate P Q
    (push A (push d (push e (push f (push g (push M.omega (push M.empty (M.env M.one))))))))
    (fun s => RawEdge M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 0) (s 1))
    (dRawEdge M 5 6 7 8 9 10 11 12 0 1)
  change M.Rel P Q B (RawEdge M A d e f g M.omega M.empty M.one) at rel
  refine ⟨P,Q,B,hP,hQ,rel.1,fun x y hx hy q => ?_⟩
  have pp := (hP (M.ordered x y)).mpr ⟨x,y,hx,hy,rfl⟩
  have qq := (hQ (M.ordered q.num q.den)).mpr ⟨q.num,q.den,q.numNat,q.denNat,rfl⟩
  apply (rel.2 _ _ pp qq).trans
  constructor
  · rintro ⟨x',y',n,k,c,hxy,hq,hc,budget⟩
    obtain ⟨ex,ey⟩ := ordered_inj hxy
    obtain ⟨en,ek⟩ := ordered_inj hq
    subst x' y' n k
    obtain ⟨l,r,a,b,a',b',u,v,jl,jr,ha,hb,hu,add,le,dl,dr⟩ := budget
    let ql := actual_radius ha
    let qr := actual_radius hb
    let qu := actual_radius hu
    exact ⟨c,hc,ql,qr,qu,(add_iff ql qr qu).mp add,(compare_iff qu q).mp le,
      (cut_test_iff ql d x _).mp ((map_at jL jl).symm ▸ dl),
      (cut_test_iff qr e _ y).mp ((map_at jR jr).symm ▸ dr)⟩
  · rintro ⟨c,hc,a,b,u,add,le,dl,dr⟩
    exact ⟨x,y,q.num,q.den,c,rfl,rfl,hc,_,_,a.num,a.den,b.num,b.den,u.num,u.den,
      (jL.2 _ hc).2,(jR.2 _ hc).2,radius_valid a,radius_valid b,radius_valid u,
      (add_iff a b u).mpr add,(compare_iff u q).mpr le,
      (cut_test_iff a d x _).mpr dl,(cut_test_iff b e _ y).mpr dr⟩

private theorem reverse_eqnum {A B : M.obj} (h : M.Equinum A B) : M.Equinum B A :=
  antisymm (sym_bound h) (small_of_equinum h)

private theorem comm_product {A B S T : M.obj}
    (ab : M.Product A B S) (ba : M.Product B A T) : M.Equinum S T := by
  obtain ⟨OA,hOA⟩ := M.cartesian M.one A
  obtain ⟨OB,hOB⟩ := M.cartesian M.one B
  obtain ⟨U,hU⟩ := M.cartesian OA B
  obtain ⟨V,hV⟩ := M.cartesian OB A
  obtain ⟨OS,hOS⟩ := M.cartesian M.one S
  obtain ⟨OT,hOT⟩ := M.cartesian M.one T
  exact equinum_transitive (reverse_eqnum (singleton_product_cardinal hOS))
    (equinum_transitive (reverse_eqnum (product_associate hOA ab hU hOS))
      (equinum_transitive (product_exchange_middle hOA hOB hU hV)
        (equinum_transitive (product_associate hOB ba hV hOT) (singleton_product_cardinal hOT))))

private theorem sum_flip {a b c : Radius M} (sum : a.sum b c) : b.sum a c := by
  obtain ⟨A,B,C,S,hA,hB,hC,hS,n,d⟩ := sum
  obtain ⟨T,hT⟩ := M.cartesian b.den a.den
  obtain ⟨D,_,hD⟩ := finite_tagged_sum
    (finite_radius_product b.numNat a.denNat hB) (finite_radius_product a.numNat b.denNat hA)
  exact ⟨B,A,D,T,hB,hA,hD,hT,equinum_transitive (tagged_swap_card hD hC) n,
    equinum_transitive (comm_product hT hS) d⟩

def Agrees (M : ZFCModel.{0}) (A d e f g : M.obj) : Prop :=
  ∀ a b, M.mem a A → M.mem b A → ∀ q : Radius M,
    q.small d (M.app f a) (M.app f b) ↔ q.small e (M.app g a) (M.app g b)

theorem witnessed_right {G H : GroupCode M} {A d e f g x c : M.obj}
    (D : MetricCuts G d) (E : MetricCuts H e)
    (jL : M.Map f A G.carrier) (jR : M.Map g A H.carrier)
    (same : Agrees M A d e f g) (hx : M.mem x G.carrier) (hc : M.mem c A) (q : Radius M) :
    Witness M A d e f g x (M.app g c) q ↔ q.small d x (M.app f c) := by
  have cL := (jL.2 _ hc).1
  have cR := (jR.2 _ hc).1
  constructor
  · rintro ⟨k,hk,a,b,u,sum,le,L,R⟩
    have km := (jL.2 _ hk).1
    exact D.upper _ _ hx cL u q le
      (D.triangle _ _ _ hx km cL a b u sum L ((same k c hk hc b).mpr R))
  · intro cut
    obtain ⟨a,le,notLe,small⟩ := D.rounded x _ hx cL q cut
    obtain ⟨b,u,sum,bu⟩ := radius_positive_slack q a le notLe
    exact ⟨c,hc,a,b,u,sum,bu,small,E.diag _ cR b⟩

theorem witnessed_left {G H : GroupCode M} {A d e f g y c : M.obj}
    (D : MetricCuts G d) (E : MetricCuts H e)
    (jL : M.Map f A G.carrier) (jR : M.Map g A H.carrier)
    (same : Agrees M A d e f g) (hc : M.mem c A) (hy : M.mem y H.carrier) (q : Radius M) :
    Witness M A d e f g (M.app f c) y q ↔ q.small e (M.app g c) y := by
  have cL := (jL.2 _ hc).1
  have cR := (jR.2 _ hc).1
  constructor
  · rintro ⟨k,hk,a,b,u,sum,le,L,R⟩
    have km := (jR.2 _ hk).1
    exact E.upper _ _ cR hy u q le
      (E.triangle _ _ _ cR km hy a b u sum ((same c k hc hk a).mp L) R)
  · intro cut
    obtain ⟨b,le,notLe,small⟩ := E.rounded _ y cR hy q cut
    obtain ⟨a,u,sum,bu⟩ := radius_positive_slack q b le notLe
    exact ⟨c,hc,a,b,u,sum_flip sum,bu,D.diag _ cL a,small⟩

/-- Actual mixed cut for the two factors over the same coded base, with
both old-radius restrictions. The multiplication on a free amalgam is
not asserted here. -/
theorem checked_mixed_restrictions {C G H : GroupCode M} {d e f g : M.obj}
    (D : MetricCuts G d) (E : MetricCuts H e)
    (jL : Embedding C G f) (jR : Embedding C H g)
    (same : Agrees M C.carrier d e f g) :
    ∃ B,
      (∀ x y, M.mem x G.carrier → M.mem y H.carrier → ∀ q : Radius M,
        q.small B x y ↔ Witness M C.carrier d e f g x y q) ∧
      (∀ x c, M.mem x G.carrier → M.mem c C.carrier → ∀ q : Radius M,
        q.small B x (M.app g c) ↔ q.small d x (M.app f c)) ∧
      (∀ c y, M.mem c C.carrier → M.mem y H.carrier → ∀ q : Radius M,
        q.small B (M.app f c) y ↔ q.small e (M.app g c) y) := by
  obtain ⟨_,_,B,_,_,_,read⟩ := mixed_graph (d := d) (e := e) jL.1.1 jR.1.1
  exact ⟨B,read,fun x c hx hc q =>
    (read _ _ hx (jR.1.1.2 c hc).1 q).trans (witnessed_right D E jL.1.1 jR.1.1 same hx hc q),
    fun c y hc hy q =>
    (read _ _ (jL.1.1.2 c hc).1 hy q).trans (witnessed_left D E jL.1.1 jR.1.1 same hc hy q)⟩

end IU16410.DouchaMixed
