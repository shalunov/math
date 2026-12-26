import IU322Ordinary
import IU322MixedTransport

/-! Internal consumer of the two published contracts. No axiom of
determinacy is used as a substitute for either missing producer. -/
open IU16410 IU823FO Set Function
open scoped Classical
noncomputable section
namespace IU322.Internal
universe u
variable (M : Model.{u})
set_option maxHeartbeats 1600000

theorem space_sub : M.sub (space M) (hat M) := by
  intro x hx
  obtain ⟨s,g,hg,f,i,_⟩ := (mem_space M _).mp hx
  exact (mem_hat M _).mpr ⟨s,g,hg,f,i⟩

theorem pair_monotone {A B : M.obj} (h : M.sub A B) :
    M.sub (pairs M A) (pairs M B) := by
  intro p hp
  obtain ⟨x,y,hx,hy,k,rfl⟩ := (mem_pairs M _ _).mp hp
  exact (mem_pairs M _ _).mpr ⟨x,y,h _ hx,h _ hy,k,rfl⟩

/-- Includes injections on the full parameter set, injections from
parameters to infinite sets, and endomorphisms of the infinite domain. -/
theorem no_merge_any (source : IU311Internal.Printed311AD M)
    (A B t : M.obj) (sub : M.sub (space M) A) (into : M.sub B (hat M))
    (ht : injection M t A B) (r s : Rule) :
    ((∀ p q, M.mem p (pairs M A) → M.mem q (pairs M A) →
      (actual M r (onPair M t p) = actual M r (onPair M t q) ↔
       actual M s (onPair M t p) = actual M s (onPair M t q))) → r = s) ∧
    ((∀ p q, M.mem p (pairs M A) → M.mem q (pairs M A) →
      (actual M r (onPair M t p) = actual M r (onPair M t q) ↔
       actual M s p = actual M s q)) → r = s) := by
  obtain ⟨e,l,c,_⟩ := source _ _ _ _ _ _ (IU311Internal.family_empty M (IU311Internal.Xh M))
    (IU311Internal.family_empty M M.Ordinal)
  have he := copy_injection M c
  have ev (a) (ha : M.mem a (space M)) := into _ (ht.2.1 a (sub _ ha))
  obtain ⟨v,o,h⟩ := IU311Internal.map_exists (space M)
    (f:=fun a => read M e (read M t a)) (by fo)
  have hv : injection M v (space M) (space M) := by
    refine ⟨o,fun a ha => ?_,fun a b ha hb eq => ?_⟩
    · rw [h a ha]
      exact he.2.1 _ (ev _ ha)
    · rw [h a ha,h b hb] at eq
      exact ht.2.2 _ _ (sub _ ha) (sub _ hb) (he.2.2 _ _ (ev a ha) (ev b hb) eq)
  have eqp (p) (hp : M.mem p (pairs M (space M))) :
      onPair M v p = onPair M e (onPair M t p) := by
    obtain ⟨x,y,hx,hy,_,rfl⟩ := (mem_pairs M _ _).mp hp
    let w : Vec M := fun i => if i = 0 then x else y
    change onPair M v (upair M w) = onPair M e (onPair M t (upair M w))
    rw [onPair_eq,onPair_eq M t]
    change imagePair M v w = onPair M e (upair M (read M t ∘ w))
    rw [onPair_eq]
    change M.pair (read M v x) (read M v y) =
      M.pair (read M e (read M t x)) (read M e (read M t y))
    rw [h _ hx,h _ hy]
  have psub := pair_monotone M sub
  have good (p) (hp : M.mem p (pairs M (space M))) :=
    pair_monotone M into _ (mapped M ht (psub _ hp))
  have transfer (k) (p q) (hp : M.mem p (pairs M (space M))) (hq : M.mem q (pairs M (space M))) :
      actual M k (onPair M v p) = actual M k (onPair M v q) ↔
      actual M k (onPair M t p) = actual M k (onPair M t q) := by
    rw [eqp _ hp,eqp _ hq]
    obtain ⟨x,hx,eq⟩ := (literal M _).mp (good p hp)
    obtain ⟨y,hy,eq'⟩ := (literal M _).mp (good q hq)
    rw [eq,eq',onPair_eq,onPair_eq]
    exact realize_on M _ (copy_shapes M c) k hx hy
  have z := no_merge_of_printed M source v hv r s
  exact ⟨fun a => z.1 fun p q hp hq => (transfer r p q hp hq).trans
      ((a _ _ (psub _ hp) (psub _ hq)).trans (transfer s p q hp hq).symm),
    fun a => z.2 fun p q hp hq => (transfer r p q hp hq).trans (a _ _ (psub _ hp) (psub _ hq))⟩

/-- All graph conclusions for any internal answer map. The premises
are the actual internal ordinal projection used by the public mixed
consumer and the unary-list source used in the thinning argument. -/
theorem fifteen_of_internal_inputs (mixed : CE321.OrdinalProjection M)
    (unary : IU311Internal.Printed311AD M) (g : M.obj)
    (hg : On M g (pairs M (space M)) (read M g)) :
    Nat.card Rule = 15 ∧ Injective (ruleCode M) ∧
    (∃ T, ∀ z, M.mem z T ↔ ∃ r : Rule, ∃ f,
      z = M.ordered (ruleCode M r) f ∧ On M f (pairs M (space M)) (actual M r)) ∧
    (∃ e, CE321.Copy M e ∧ injection M e (hat M) (space M) ∧
      (∃ G, On M G (pairs M (hat M)) (read M g ∘ onPair M e)) ∧
      (∃ Q, ∀ p q, M.mem (M.ordered p q) Q ↔ M.mem p (pairs M (hat M)) ∧
        M.mem q (pairs M (hat M)) ∧ read M g (onPair M e p) = read M g (onPair M e q)) ∧
      (∃! r : Rule, ∀ p q, M.mem p (pairs M (hat M)) → M.mem q (pairs M (hat M)) →
        (read M g (onPair M e p) = read M g (onPair M e q) ↔ actual M r p = actual M r q)) ∧
      (∀ r, ∃ f, On M f (pairs M (space M)) (actual M r) ∧
        ∃! s : Rule, ∀ p q, M.mem p (pairs M (hat M)) → M.mem q (pairs M (hat M)) →
          (read M f (onPair M e p) = read M f (onPair M e q) ↔ actual M s p = actual M s q)) ∧
      ∀ r p q, M.mem p (pairs M (hat M)) → M.mem q (pairs M (hat M)) →
        (actual M r (onPair M e p) = actual M r (onPair M e q) ↔ actual M r p = actual M r q)) ∧
    (∀ r s, (∀ p q, M.mem p (pairs M (space M)) → M.mem q (pairs M (space M)) →
      (actual M r p = actual M r q ↔ actual M s p = actual M s q)) → r = s) ∧
    ∀ A B t, M.sub (space M) A → M.sub B (hat M) → injection M t A B → ∀ r s,
      ((∀ p q, M.mem p (pairs M A) → M.mem q (pairs M A) →
        (actual M r (onPair M t p) = actual M r (onPair M t q) ↔
         actual M s (onPair M t p) = actual M s (onPair M t q))) → r = s) ∧
      ((∀ p q, M.mem p (pairs M A) → M.mem q (pairs M A) →
        (actual M r (onPair M t p) = actual M r (onPair M t q) ↔
         actual M s p = actual M s q)) → r = s) := by
  obtain ⟨e,c,i,k⟩ := mixed_transport M mixed g
  have p := ce_preserves M c
  obtain ⟨G,unique,all⟩ := model_on_one_copy M e g i hg
    (fun x hx => (shape_eq M fourLabels _ _).mpr (p x hx)) k
  obtain ⟨_,_,_,_,Q⟩ := graph_composition M e g _ _ i hg
  refine ⟨fifteen,ruleCode_inj M,rule_table M _,⟨e,c,i,G,Q,unique,all,?_⟩,
    fun _ _ => infinite_distinct M,no_merge_any M unary⟩
  intro r a b ha hb
  obtain ⟨x,hx,rfl⟩ := (literal M _).mp ha
  obtain ⟨y,hy,rfl⟩ := (literal M _).mp hb
  rw [onPair_eq,onPair_eq]
  exact realize_on M _ p r hx hy

end IU322.Internal
