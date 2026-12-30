import RelayShortExtenderCopyTestsNative
import NeemanOrigin

/-! The two tables are the unary and ordered-pair presentations of the
short extender. A representing function has to belong to the predecessor
itself. The tests, labels and quotient live in the ambient interpretation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9500000
open IU16410 IU16410.ZFCModel IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {Q κ Λ E F T R D B f g a b p q s x y : M.obj}

def Terms (M : ZFCModel.{0}) (Q κ Λ E T : M.obj) :=
  ∀ p, M.mem p T ↔ ShortRepresentative M κ Q Q E Λ p

theorem terms (M : ZFCModel.{0}) (Q κ Λ E : M.obj) : ∃ T, Terms M Q κ Λ E T := by
  obtain ⟨U,u⟩ := M.cartesian Q Λ
  obtain ⟨T,t⟩ := M.cut U (push κ (push Q (push E (M.env Λ))))
    (fun v => ShortRepresentative M (v 1) (v 2) (v 2) (v 3) (v 4) (v 0))
    (by unfold ShortRepresentative PartialFunctionOn LevyGraph; sets16410)
  change ∀ p, M.mem p T ↔ M.mem p U ∧ ShortRepresentative M κ Q Q E Λ p at t
  refine ⟨T,fun p => (t p).trans ⟨And.right,?_⟩⟩
  intro r
  obtain ⟨f,a,D,B,h,k,_,_,_,e⟩ := r
  exact ⟨(u _).mpr ⟨_,_,h,k,e⟩,f,a,D,B,h,k,by assumption,by assumption,by assumption,e⟩

/-- The length-two instance of the countable fibre requirement.
There is no quantification over candidate ultrapowers or their elements.
Only the original binary table and internal edge-labelled sequences occur. -/
def PairFiber (M : ZFCModel.{0}) (κ Λ F : M.obj) :=
  ∀ l C s, M.Map l M.omega Λ → M.Map s M.omega C →
    (∀ i, M.mem i M.omega → ∃ B, M.atPair F (M.app s i) B ∧
      M.mem (M.ordered (M.app l (M.succ i)) (M.app l i)) B) →
    ∃ v, M.Map v M.omega κ ∧ ∀ i, M.mem i M.omega →
      M.mem (M.ordered (M.app v (M.succ i)) (M.app v i)) (M.app s i)

theorem split_terms (t : Terms M Q κ Λ E T) (m : M.Map s M.omega T) :
    ∃ f l, M.Map f M.omega Q ∧ M.Map l M.omega Λ ∧
      ∀ i, M.mem i M.omega →
        M.app s i = M.ordered (M.app f i) (M.app l i) ∧
        ∃ D, PartialFunctionOn M κ Q (M.app f i) D := by
  obtain ⟨U,u⟩ := M.relate M.omega Q (M.env s) (fun v =>
    ∃ p a, M.atPair (v 2) (v 0) p ∧ p = M.ordered (v 1) a) (by sets16410)
  change M.Rel M.omega Q U (fun i x => ∃ p a, M.atPair s i p ∧ p = M.ordered x a) at u
  obtain ⟨V,v⟩ := M.relate M.omega Λ (M.env s) (fun w =>
    ∃ p x, M.atPair (w 2) (w 0) p ∧ p = M.ordered x (w 1)) (by sets16410)
  change M.Rel M.omega Λ V (fun i a => ∃ p x, M.atPair s i p ∧ p = M.ordered x a) at v
  obtain ⟨f,mf,pf⟩ := select u (by
    intro i hi
    obtain ⟨_,_,_,_,h,_,_,_,_,e⟩ := (t _).mp (m.2 _ hi).1
    exact ⟨_,h,_,_,(m.2 _ hi).2,e⟩)
  obtain ⟨l,ml,pl⟩ := select v (by
    intro i hi
    obtain ⟨_,_,_,_,_,h,_,_,_,e⟩ := (t _).mp (m.2 _ hi).1
    exact ⟨_,h,_,_,(m.2 _ hi).2,e⟩)
  refine ⟨f,l,mf,ml,fun i hi => ?_⟩
  obtain ⟨x,a,D,_,_,_,h,_,_,e⟩ := (t _).mp (m.2 _ hi).1
  obtain ⟨_,_,p,ep⟩ := pf _ hi
  obtain ⟨_,_,q,eq⟩ := pl _ hi
  rw [←map_at m p] at ep
  rw [←map_at m q] at eq
  rw [(ordered_inj (M := M) (ep.symm.trans e)).1,(ordered_inj (M := M) (eq.symm.trans e)).2]
  exact ⟨e,D,h⟩

theorem actual_test_sequence (t : Terms M Q κ Λ E T) (m : M.Map s M.omega T)
    (desc : ∀ i, M.mem i M.omega → ShortExtenderRead M F (M.app s (M.succ i)) (M.app s i) false) :
    ∃ f l C S, M.Map f M.omega Q ∧ M.Map l M.omega Λ ∧ M.Map S M.omega C ∧
      ∀ i, M.mem i M.omega → (∃ D, PartialFunctionOn M κ Q (M.app f i) D) ∧
        ShortBinaryTest M (M.app f (M.succ i)) (M.app f i) (M.app S i) false ∧
        ∃ B, M.atPair F (M.app S i) B ∧ M.mem (M.ordered (M.app l (M.succ i)) (M.app l i)) B := by
  obtain ⟨f,l,mf,ml,h⟩ := split_terms t m
  obtain ⟨U,u⟩ := M.cartesian κ κ
  obtain ⟨R,r⟩ := M.relate M.omega (M.power U) (M.env f)
    (fun v => ∃ n a b, n = M.succ (v 0) ∧ M.atPair (v 2) n a ∧
      M.atPair (v 2) (v 0) b ∧ ShortBinaryTest M a b (v 1) false)
    (by unfold ShortBinaryTest testAt; simp only [Bool.false_eq_true,ite_false]; sets16410)
  change M.Rel M.omega (M.power U) R (fun i Y => ∃ n a b, n = M.succ i ∧ M.atPair f n a ∧
    M.atPair f i b ∧ ShortBinaryTest M a b Y false) at r
  obtain ⟨S,ms,v⟩ := select r (by
    intro i hi
    have sw := M.laws.infinity.1.2 _ hi
    obtain ⟨_,a⟩ := (h _ sw).2
    obtain ⟨_,b⟩ := (h _ hi).2
    obtain ⟨Y,sub,test⟩ := actual_short_binary_test u a b false
    exact ⟨_,(M.laws.power_spec _ _).mpr sub,_,_,_,rfl,(mf.2 _ sw).2,(mf.2 _ hi).2,test⟩)
  refine ⟨f,l,_,S,mf,ml,ms,fun i hi => ?_⟩
  obtain ⟨_,_,_,rfl,p,q,test⟩ := v i hi
  rw [←map_at mf p,←map_at mf q] at test
  have a := desc _ hi
  rw [(h _ (M.laws.infinity.1.2 _ hi)).1,(h _ hi).1] at a
  obtain ⟨_,_,_,_,Z,W,e,g,z,zw,read⟩ := a
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) g
  have same : Z = M.app S i := M.laws.ext _ _ (fun u => (z u).trans (test u).symm)
  exact ⟨(h _ hi).2,test,W,same ▸ zw,read⟩

end IU13B1.Neeman
