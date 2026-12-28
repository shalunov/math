import IU13BCertBounds

namespace IU13B.ModelBT.Wadge.Projective.Short.Certificate
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 2200000


open Candidate IU11121.Forcing.Syntax
variable {Q J : Env M → Prop}

theorem Absolute.congr (q : Absolute M Q) (e : ∀ s, Q s ↔ J s) : Absolute M J := by
  obtain ⟨φ,d,u⟩ := q
  exact ⟨φ,fun s => (d s).trans (e s),fun T t s m => (u T t s m).trans (e s)⟩

theorem Absolute.some {R : Env M → M.obj → Prop}
    (q : Absolute M (fun s => R (fun i => s (i+1)) (s 0)))
    (small : ∀ T, M.isTrans T → ∀ s, Inside M T s → ∀ x, R s x → M.mem x T) :
    Absolute M (fun s => ∃ x, R s x) := by
  obtain ⟨φ,d,u⟩ := q
  refine ⟨ex φ,fun s => (holds_ex _ s _).trans (exists_congr fun x => d (push x s)),?_⟩
  intro T t s m
  rw [sat_ex]
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨x,(u _ t _ (extend m hx)).mp h⟩
  rintro ⟨x,h⟩
  have hx := small _ t _ m x h
  exact ⟨x,hx,(u _ t _ (extend m hx)).mpr h⟩

theorem sat_either (M : ZFCModel.{0}) (T : M.obj) (s : Env M) (φ ψ : Formula) :
    Sat M T M.mem s (either φ ψ) ↔ Sat M T M.mem s φ ∨ Sat M T M.mem s ψ := by
  change (¬Sat M T M.mem s φ → Sat M T M.mem s ψ) ↔ _
  rw [imp_iff_not_or,not_not]

theorem sat_iffF (M : ZFCModel.{0}) (T : M.obj) (s : Env M) (φ ψ : Formula) :
    Sat M T M.mem s (iffF φ ψ) ↔ (Sat M T M.mem s φ ↔ Sat M T M.mem s ψ) := by
  rw [iffF,sat_both,Sat,Sat]
  exact iff_iff_implies_and_implies.symm

theorem pairEq (M : ZFCModel.{0}) (z i j : Nat) :
    Absolute M (fun s => s z = M.pair (s i) (s j)) := by
  refine ⟨Syntax.pair i j z,fun s => holds_pair _ s M.laws _ _ _,?_⟩
  intro T t s m
  rw [Syntax.pair, Sat]
  simp only [sat_iffF,sat_either]
  change (∀ x, M.mem x T → (M.mem x (s z) ↔ x = s i ∨ x = s j)) ↔ _
  constructor
  · intro h
    apply M.laws.ext
    intro x
    rw [M.laws.pair_spec]
    exact ⟨fun l => (h x (t _ (m z) _ l)).mp l,
      fun e => (h x (e.elim (fun u => u.symm ▸ m i) (fun u => u.symm ▸ m j))).mpr e⟩
  intro e x _
  rw [e,M.laws.pair_spec]

theorem orderedEq (M : ZFCModel.{0}) (z i j : Nat) :
    Absolute M (fun s => s z = M.ordered (s i) (s j)) := by
  have c : Absolute M (fun s => ∃ a b, a = M.pair (s i) (s i) ∧
      b = M.pair (s i) (s j) ∧ s z = M.pair a b) := by
    apply Absolute.some
    · apply Absolute.some
      · exact (pairEq M 1 (i+2) (i+2)).both ((pairEq M 0 (i+2) (j+2)).both (pairEq M (z+2) 1 0))
      rintro T t s m b ⟨_,_,e⟩
      change s (z+1) = M.pair (s 0) b at e
      exact (pair_inside t (e ▸ m (z+1))).2
    rintro T t s m a ⟨b,_,_,e⟩
    exact (pair_inside t (e ▸ m z)).1
  exact c.congr fun _ => ⟨fun ⟨_,_,rfl,rfl,e⟩ => e,fun e => ⟨_,_,rfl,rfl,e⟩⟩

theorem edge (M : ZFCModel.{0}) (E p q : Nat) :
    Absolute M (fun s => M.atPair (s E) (s p) (s q)) := by
  have c : Absolute M (fun s => ∃ z, M.mem z (s E) ∧ z = M.ordered (s p) (s q)) := by
    apply Absolute.some ((atom M 0 (E+1)).both (orderedEq M 0 (p+1) (q+1)))
    exact fun _ t _ m _ e => t _ (m E) _ e.1
  exact c.congr fun _ => ⟨fun ⟨_,h,e⟩ => show M.mem (M.ordered _ _) _ from e ▸ h,
    fun h => ⟨_,h,rfl⟩⟩

end IU13B.ModelBT.Wadge.Projective.Short.Certificate
