import DyaTriples
/-! Two successive presentations. Countability of the outside carrier is
used only in the final existence example, never for closure, valuation,
coding, density, or readback. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic
variable {V : ZFCModel.{0}}



variable {A : Stock V} {G : Set V.obj}

theorem dyadic_stages (V : ZFCModel.{0}) :
    ∃ (A : Stock V) (L : Tables A) (U N : V.obj) (e : EdgeName A N),
      Checked V (pres V).carrier A.Q U ∧ UnionName V (unionName V) ∧
      Nonempty (Presentation (tripleOrder A)) ∧
      (∀ p τ, Valid V p → Forces (first V) (push τ (V.env U)) stableMem p →
        ∃ q s H, Refines (first V) q p ∧ Triple A (V.ordered q (V.ordered s H)) ∧
          Matches (first V) q τ (V.app L.labelsMap (V.ordered s H))) ∧
      ∀ {G : Set V.obj} (g : Generic (first V) G),
        (Ext g).Val (gen g) (ck g (unionName V)) (F g) ∧
        F g = (Ext g).sUnion (gen g) ∧ (Ext g).Map (F g) (C (Ext g)) (C (Ext g)) ∧
        (∀ p, Valid V p → (p ∈ G ↔ (Ext g).sub (ck g p) (F g))) ∧
        (∀ x, V.mem x (C V) → Eventual V V.omega x → (Ext g).app (F g) (ck g x) = (Ext g).empty) ∧
        ck g (C V) = C (Ext g) ∧
        (Ext g).Val (gen g) (ck g U) (secondPresentation A e g).carrier ∧
        g.name U = (refresh A g).Q ∧
        (Ext g).Val (gen g) (ck g N) (secondPresentation A e g).edges ∧
        (∀ a b, (Ext g).atPair (g.name N) a b ↔ Refines (successor A g) a b) ∧
        ∀ a b, V.mem a A.Q → V.mem b A.Q →
          ((successor A g).below (g.name (V.app L.labelsMap a)) (g.name (V.app L.labelsMap b)) ↔
            ∃ p ∈ G, extendsAt V L.D (slot V p) V.one (V.app L.labelsMap a) (V.app L.labelsMap b)) := by
  obtain ⟨A⟩ := stock_exists V
  obtain ⟨L⟩ := tables_exist A
  obtain ⟨U,c,d⟩ := carrier_name A
  obtain ⟨N,e⟩ := edge_name A
  refine ⟨A,L,U,N,e,c,(union_exists V).choose_spec,triple_presentation A,
    fun _ _ hp h => L.dense_name c h hp,?_⟩
  intro G g
  exact ⟨f_val g,f_union g,real_assignment g,fun _ hp => recover g hp,
    fun _ hx w => dyadic_zero g hx w,real_space g,(d g).2,(d g).1,
    literal_val (pres V) g N,edge_valuation A e g,fun _ _ h k => L.read g h k⟩

theorem successive_generics [Countable V.obj] (A : Stock V) {p N : V.obj}
    (hp : Valid V p) (e : EdgeName A N) :
    ∃ G, p ∈ G ∧ ∃ g : Generic (first V) G,
      Countable (Ext g).obj ∧ (Ext g).mem (ck g p) (gen g) ∧
      ∀ a, (Ext g).mem a (refresh A g).Q →
        ∃ B, a ∈ B ∧ ∃ k : Generic (successor A g) B,
          Countable (extension (secondPresentation A e g) k).obj ∧
          (extension (secondPresentation A e g) k).mem
            (check (secondPresentation A e g) k a) (filterObj (secondPresentation A e g) k) := by
  obtain ⟨G,h,g,count,m,_⟩ := presented_extension (pres V) hp
  refine ⟨G,h,g,count,m,?_⟩
  let _ : Countable (Ext g).obj := count
  intro a ha
  obtain ⟨B,u,k,d,x,_⟩ := presented_extension (secondPresentation A e g) ha
  exact ⟨B,u,k,d,x⟩

end IU13B2.Dyadic
