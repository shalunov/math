import IU15103

/-!
A direct type check of each printed clause. The statements below use only
Lean and Mathlib vocabulary. In particular the small-block condition is given
on each fibre of the partition, with the cardinal ρ itself on the right.
-/
open Cardinal
open scoped Classical commutatorElement
universe u v
namespace Width.Printed

theorem lie_width (ρ : Cardinal.{u}) (hρ : ℵ₀ ≤ ρ) (k : Type u) [Field k] :
    ∃ (A : Type u) (_a : AddCommGroup A) (_m : Module k A) (m : A →ₗ[k] A →ₗ[k] A),
    Module.rank k A = ρ ∧
    ((∀ x, m x x = 0) ∧
        (∀ x y t, m (m x y) t + m (m y t) x + m (m t x) y = 0)) ∧
    (let Z := Submodule.span k {w | ∃ x y t, m (m x y) t = w}
     Module.rank k Z = 1 ∧ ∀ x ∈ Z, ∀ y, m x y = 0 ∧ m y x = 0) ∧
    (∃ (Q : Type u) (_a : AddCommGroup Q) (_m : Module k Q)
        (q : Q →ₗ[k] Q →ₗ[k] Q) (π : A →ₗ[k] Q),
      ((∀ x, q x x = 0) ∧
        (∀ x y t, q (q x y) t + q (q y t) x + q (q t x) y = 0)) ∧
      Function.Surjective π ∧ (∀ x y, π (m x y) = q (π x) (π y)) ∧
      (∀ x y z, q (q x y) z = 0) ∧ (∀ x y z, q x (q y z) = 0) ∧
      (∀ x, π x = 0 → ∀ y, m x y = 0 ∧ m y x = 0) ∧
      ∃ s : Module.Basis ρ.ord.ToType k Q, ∃ d : Q →ₗ[k] Q,
        (∀ x y, d (q x y) = q (d x) (d y)) ∧ ∀ j, d (s j) = 0) ∧
    (∀ (H : Type v) [AddCommGroup H] [Module k H] (h : H →ₗ[k] H →ₗ[k] H),
      ((∀ x, h x x = 0) ∧
        (∀ x y t, h (h x y) t + h (h y t) x + h (h t x) y = 0)) →
      ∀ (Q : Type v) [AddCommGroup Q] [Module k Q]
        (q : Q →ₗ[k] Q →ₗ[k] Q) (π : H →ₗ[k] Q),
      ((∀ x, q x x = 0) ∧
        (∀ x y t, q (q x y) t + q (q y t) x + q (q t x) y = 0)) →
      Function.Surjective π → (∀ x y, π (h x y) = q (π x) (π y)) →
      (∀ x, π x = 0 → ∀ y, h x y = 0 ∧ h y x = 0) →
      (∀ x y z, q (q x y) z = 0) → (∀ x y z, q x (q y z) = 0) →
      ∀ (J B : Type v) (g : J → Q) (b : J → B),
      (∀ P : Q → Prop, P 0 → (∀ j, P (g j)) →
        (∀ x y, P x → P y → P (x + y)) → (∀ (r : k) x, P x → P (r • x)) →
        (∀ x y, P x → P y → P (q x y)) → ∀ x, P x) →
      (∀ i, ∃ d : Q →ₗ[k] Q, (∀ x y, d (q x y) = q (d x) (d y)) ∧
          (∀ j, b j = i → d (g j) = 0) ∧ (∀ j, b j ≠ i → d (g j) = g j)) →
      (∀ i, lift.{u} #{j | b j = i} < lift.{v} ρ) →
      ∀ e : A →ₗ[k] H, (∀ x y, e (m x y) = h (e x) (e y)) → ¬ Function.Injective e) := by
  obtain ⟨A,a,mk,m,rank,law,layer,one,lower⟩ :=
    (exact_width_at_every_infinite_cardinal.{u,v} ρ hρ).1 k
  refine ⟨A,a,mk,m,rank,law,layer,?_,?_⟩
  · obtain ⟨Q,aq,mq,q,π,lq,onto,hom,l,r,ker,s,_,del⟩ := one
    obtain ⟨d,prod,kill,_⟩ := del PUnit.unit
    exact ⟨Q,aq,mq,q,π,lq,onto,hom,l,r,ker,s,d,prod,fun i => kill i rfl⟩
  · intro H _ _ h lh Q aq mq q π lq onto hom ker l r J B g b gen del small
    exact lower H h ⟨lh,Q,aq,mq,q,π,lq,onto,hom,ker,l,r,J,B,g,b,gen,del,
      by rw [mk_ord_toType]; exact small⟩

theorem associative_width (ρ : Cardinal.{u}) (hρ : ℵ₀ ≤ ρ) (k : Type u) [Field k] :
    ∃ (A : Type u) (_a : AddCommGroup A) (_m : Module k A) (m : A →ₗ[k] A →ₗ[k] A),
    Module.rank k A = ρ ∧
    (∀ x y t, m (m x y) t = m x (m y t)) ∧
    (let Z := Submodule.span k {w | ∃ x y t, m (m x y) t = w}
     Module.rank k Z = 1 ∧ ∀ x ∈ Z, ∀ y, m x y = 0 ∧ m y x = 0) ∧
    (∃ (Q : Type u) (_a : AddCommGroup Q) (_m : Module k Q)
        (q : Q →ₗ[k] Q →ₗ[k] Q) (π : A →ₗ[k] Q),
      (∀ x y t, q (q x y) t = q x (q y t)) ∧
      Function.Surjective π ∧ (∀ x y, π (m x y) = q (π x) (π y)) ∧
      (∀ x y z, q (q x y) z = 0) ∧ (∀ x y z, q x (q y z) = 0) ∧
      (∀ x, π x = 0 → ∀ y, m x y = 0 ∧ m y x = 0) ∧
      ∃ s : Module.Basis ρ.ord.ToType k Q, ∃ d : Q →ₗ[k] Q,
        (∀ x y, d (q x y) = q (d x) (d y)) ∧ ∀ j, d (s j) = 0) ∧
    (∀ (H : Type v) [AddCommGroup H] [Module k H] (h : H →ₗ[k] H →ₗ[k] H),
      (∀ x y t, h (h x y) t = h x (h y t)) →
      ∀ (Q : Type v) [AddCommGroup Q] [Module k Q]
        (q : Q →ₗ[k] Q →ₗ[k] Q) (π : H →ₗ[k] Q),
      (∀ x y t, q (q x y) t = q x (q y t)) →
      Function.Surjective π → (∀ x y, π (h x y) = q (π x) (π y)) →
      (∀ x, π x = 0 → ∀ y, h x y = 0 ∧ h y x = 0) →
      (∀ x y z, q (q x y) z = 0) → (∀ x y z, q x (q y z) = 0) →
      ∀ (J B : Type v) (g : J → Q) (b : J → B),
      (∀ P : Q → Prop, P 0 → (∀ j, P (g j)) →
        (∀ x y, P x → P y → P (x + y)) → (∀ (r : k) x, P x → P (r • x)) →
        (∀ x y, P x → P y → P (q x y)) → ∀ x, P x) →
      (∀ i, ∃ d : Q →ₗ[k] Q, (∀ x y, d (q x y) = q (d x) (d y)) ∧
          (∀ j, b j = i → d (g j) = 0) ∧ (∀ j, b j ≠ i → d (g j) = g j)) →
      (∀ i, lift.{u} #{j | b j = i} < lift.{v} ρ) →
      ∀ e : A →ₗ[k] H, (∀ x y, e (m x y) = h (e x) (e y)) → ¬ Function.Injective e) := by
  obtain ⟨A,a,mk,m,rank,law,layer,one,lower⟩ :=
    (exact_width_at_every_infinite_cardinal.{u,v} ρ hρ).2.1 k
  refine ⟨A,a,mk,m,rank,law,layer,?_,?_⟩
  · obtain ⟨Q,aq,mq,q,π,lq,onto,hom,l,r,ker,s,_,del⟩ := one
    obtain ⟨d,prod,kill,_⟩ := del PUnit.unit
    exact ⟨Q,aq,mq,q,π,lq,onto,hom,l,r,ker,s,d,prod,fun i => kill i rfl⟩
  · intro H _ _ h lh Q aq mq q π lq onto hom ker l r J B g b gen del small
    exact lower H h ⟨lh,Q,aq,mq,q,π,lq,onto,hom,ker,l,r,J,B,g,b,gen,del,
      by rw [mk_ord_toType]; exact small⟩

theorem group_width (ρ : Cardinal.{u}) (hρ : ℵ₀ ≤ ρ) (p : ℕ) (prime : p.Prime) (hp : 3 < p) :
    ∃ (G : Type u) (_g : Group G), #G = ρ ∧ Monoid.exponent G = p ∧
    Group.IsNilpotent G ∧ Group.nilpotencyClass G = 3 ∧
    Nat.card ↥((⊤ : Subgroup G).lowerCentralSeries 2) = p ∧
    (∃ (Q : Type u) (_q : Group Q) (π : G →* Q), Function.Surjective π ∧
      (∀ a b c : Q, ⁅⁅a,b⁆,c⁆ = 1) ∧ (∀ x y : G, π x = 1 → ⁅x,y⁆ = 1) ∧
      ∃ s : ρ.ord.ToType ≃ Q, Subgroup.closure (Set.range s) = ⊤ ∧
        ∃ d : Q →* Q, ∀ i, d (s i) = 1) ∧
    (∀ (H Q : Type v) [Group H] [Group Q] (π : H →* Q),
      Function.Surjective π → (∀ x y : H, π x = 1 → ⁅x,y⁆ = 1) →
      (∀ a b c : Q, ⁅⁅a,b⁆,c⁆ = 1) →
      ∀ (J B : Type v) (g : J → Q) (b : J → B),
        Subgroup.closure (Set.range g) = ⊤ →
        (∀ i, ∃ d : Q →* Q, ∀ j, d (g j) = if b j = i then 1 else g j) →
        (∀ i, lift.{u} #{j | b j = i} < lift.{v} ρ) →
        ∀ e : G →* H, ¬ Function.Injective e) := by
  obtain ⟨G,g,card,ex,nil,cl,ord,one,lower⟩ :=
    (exact_width_at_every_infinite_cardinal.{u,v} ρ hρ).2.2 p prime hp
  refine ⟨G,g,card,ex,nil,cl,ord,one,?_⟩
  intro H Q _ inst π onto ker two J B s b gen del small
  exact lower H ⟨Q,inst,π,onto,ker,two,J,B,s,b,gen,del,by rw [mk_ord_toType]; exact small⟩

end Width.Printed
