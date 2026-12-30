import SharpParsedSyntax

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
open IU16410 IU16410.ZFCModel

namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

/-- Lift the code rank to an arbitrary internal assignment stock.
This variant of sharp_evaluation_domain keeps the input stock E. -/
private theorem emStockDomain {Codes K : V.obj} (E : V.obj) (rk : V.Map K Codes V.omega) :
    ∃ D Rank, V.Product Codes E D ∧ V.Map Rank D V.omega ∧
      ∀ c e, V.mem c Codes → V.mem e E → V.app Rank (V.ordered c e) = V.app K c := by
  obtain ⟨D,hD⟩ := V.cartesian Codes E
  let value (p n : V.obj) := ∃ c e, p = V.ordered c e ∧ V.atPair K c n
  obtain ⟨F,hF⟩ := V.relate D V.omega (V.env K)
    (fun s => ∃ c e, s 0 = V.ordered c e ∧ V.atPair (s 2) c (s 1))
    (by int16410)
  change V.Rel D V.omega F value at hF
  have total (p : V.obj) (hp : V.mem p D) :
      ∃ n, V.mem n V.omega ∧ value p n ∧ ∀ m, V.mem m V.omega → value p m → m = n := by
    obtain ⟨c,e,hc,_,rfl⟩ := (hD p).mp hp
    refine ⟨V.app K c,(rk.2 c hc).1,⟨c,e,rfl,(rk.2 c hc).2⟩,?_⟩
    rintro m _ ⟨c',e',ce,r⟩
    obtain ⟨eq,_⟩ := ordered_inj (M := V) ce
    exact (map_at rk (eq.symm ▸ r)).symm
  obtain ⟨map,read⟩ := hF.map total
  refine ⟨D,F,hD,map,?_⟩
  intro c e hc he
  obtain ⟨c',e',eq,rel⟩ := read _ ((hD _).mpr ⟨c,e,hc,he,rfl⟩)
  obtain ⟨q,_⟩ := ordered_inj (M := V) eq
  exact (map_at rk (q.symm ▸ rel)).symm

/-- Body relation restricted to the actual node set D, including all
pushes between its members. -/
private theorem emStockBody (D U F : V.obj) :
    ∃ H, V.Rel D D H (fun p q => ∃ c c' e t x, p = V.ordered c e ∧
      q = V.ordered c' t ∧ V.atPair F c c' ∧ V.mem x U ∧ sharpAssignmentPush V e t x) := by
  obtain ⟨H,hH⟩ := V.relate D D (push F (push U (push V.empty (V.env V.omega))))
    (fun s => ∃ c c' e t x, s 0 = V.ordered c e ∧ s 1 = V.ordered c' t ∧
      V.atPair (s 2) c c' ∧ V.mem x (s 3) ∧ V.atPair t (s 4) x ∧
      ∀ n m y, V.mem n (s 5) → m = V.succ n → V.atPair e n y → V.atPair t m y)
    (by
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply (ZFCModel.D.orderedEq V 5 4 2).both
      apply (ZFCModel.D.orderedEq V 6 3 1).both
      apply (ZFCModel.D.atPair V 10 4 3).both
      apply (ZFCModel.D.atom V 0 11).both
      apply (ZFCModel.D.atPair V 1 12 0).both
      apply ZFCModel.D.every
      apply ZFCModel.D.every
      apply ZFCModel.D.every
      exact (ZFCModel.D.atom V 2 16).imp ((ZFCModel.D.succEq V 1 2).imp
        ((ZFCModel.D.atPair V 5 2 0).imp (ZFCModel.D.atPair V 4 1 0))))
  change V.Rel D D H (fun p q => ∃ c c' e t x, p = V.ordered c e ∧
    q = V.ordered c' t ∧ V.atPair F c c' ∧ V.mem x U ∧ sharpAssignmentPush V e t x) at hH
  exact ⟨H,hH⟩

/-- Build the actual ranked Tarski table over the specified code and
assignment stocks. For a push-closed stock, the body ranges over each
point of U. Construction of the table itself needs only rank decrease. -/
theorem sharp_actual_em_restricted_table (U E Codes K EqL EqR MemL MemR Mark Par Fl Fr Bdy : V.obj)
    (rk : V.Map K Codes V.omega)
    (decrease : ∀ c c', V.mem c Codes → V.mem c' Codes →
      (V.atPair Fl c c' ∨ V.atPair Fr c c' ∨ V.atPair Bdy c c') →
      V.mem (V.app K c') (V.app K c)) :
    ∃ D Rank A L R Q H S,
      V.Product Codes E D ∧
      V.Map Rank D V.omega ∧ sharpChildren V D Rank L R H ∧
      (∀ p, V.mem p A ↔ V.mem p D ∧
        (∃ c g, p = V.ordered c g ∧ sharpAtomic V EqL EqR MemL MemR Mark Par c g)) ∧
      (∀ p, V.mem p Q ↔ V.mem p D ∧ (∃ c g b, p = V.ordered c g ∧ V.atPair Bdy c b)) ∧
      V.Rel D D L (fun p q => ∃ c c' e,
        p = V.ordered c e ∧ q = V.ordered c' e ∧ V.atPair Fl c c') ∧
      V.Rel D D R (fun p q => ∃ c c' e,
        p = V.ordered c e ∧ q = V.ordered c' e ∧ V.atPair Fr c c') ∧
      (∀ p q, V.mem p D → V.mem q D →
        (V.atPair H p q ↔ ∃ c c' e t x, p = V.ordered c e ∧ q = V.ordered c' t ∧
          V.atPair Bdy c c' ∧ V.mem x U ∧ sharpAssignmentPush V e t x)) ∧
      (∀ p, V.mem p S ↔ V.mem p D ∧ sharpTruthStep V A L R Q H S p) := by
  obtain ⟨D,Rank,nodes,rank,read⟩ := emStockDomain E rk
  obtain ⟨A,ha⟩ := sharp_atomic_graph V D EqL EqR MemL MemR Mark Par
  obtain ⟨Q,hq⟩ := sharp_quantifier_mask V D Bdy
  obtain ⟨L,hL⟩ := sharp_bounded_lift D Fl
  obtain ⟨R,hR⟩ := sharp_bounded_lift D Fr
  obtain ⟨H,hH⟩ := emStockBody D U Bdy
  have rm (c g p : V.obj) (hp : V.mem p D) (e : p = V.ordered c g) :
      V.mem c Codes ∧ V.app Rank p = V.app K c := by
    obtain ⟨b,t,hb,ht,eq⟩ := (nodes _).mp hp
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (e.symm.trans eq)
    exact ⟨hb,e.symm ▸ read c g hb ht⟩
  have lower (p q c c' g t : V.obj) (hp : V.mem p D) (hq : V.mem q D)
      (e : p = V.ordered c g) (e' : q = V.ordered c' t)
      (edge : V.atPair Fl c c' ∨ V.atPair Fr c c' ∨ V.atPair Bdy c c') :
      V.mem q D ∧ V.mem (V.app Rank q) (V.app Rank p) := by
    obtain ⟨hc,hp'⟩ := rm c g p hp e
    obtain ⟨hc',hq'⟩ := rm c' t q hq e'
    rw [hp',hq']
    exact ⟨hq,decrease c c' hc hc' edge⟩
  have children : sharpChildren V D Rank L R H := by
    intro p q hp e
    rcases e with l|r|h
    · have hq := (sharp_rel_bound hL p q l).2
      obtain ⟨c,c',g,a,b,f⟩ := (hL.2 p q hp hq).mp l
      exact lower p q c c' g g hp hq a b (.inl f)
    · have hq := (sharp_rel_bound hR p q r).2
      obtain ⟨c,c',g,a,b,f⟩ := (hR.2 p q hp hq).mp r
      exact lower p q c c' g g hp hq a b (.inr (.inl f))
    · have hq := (sharp_rel_bound hH p q h).2
      obtain ⟨c,c',g,t,_,a,b,f,_,_⟩ := (hH.2 p q hp hq).mp h
      exact lower p q c c' g t hp hq a b (.inr (.inr f))
  obtain ⟨S,s⟩ := sharp_internal_tarski (A := A) (Q := Q) rank children
  exact ⟨D,Rank,A,L,R,Q,H,S,nodes,rank,children,ha,hq,hL,hR,hH.2,s⟩

/-- The bounded collapse uses exactly those assignments which occur
as members of T. This stock is cut in the ambient model and does not
assume closure of T under ambient function spaces. -/
theorem sharp_actual_em_restricted_stock (T U : V.obj) :
    ∃ E, ∀ a, V.mem a E ↔ V.mem a T ∧ V.Map a V.omega U := by
  obtain ⟨E,h⟩ := V.cut T (push V.omega (V.env U))
    (fun s => V.Map (s 0) (s 1) (s 2)) (D.graph V 0 1 2)
  exact ⟨E,h⟩

end IU13B2.Dyadic.InternalTree.Loom
