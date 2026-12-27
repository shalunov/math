import AllNameValues1794

/-! First-order ground closure. Bound variables range only over sets.
No external predicate on the ground is admitted as a separation parameter. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

inductive Term (V : Obj.{u}) : {X : Type (u+2)} → (X → Obj.{u}) → Prop
  | root : Term V (fun x : Obj.{u} => x)
  | here {X : Type (u+2)} : Term V (fun x : X × Obj.{u} => x.2)
  | lift {X} {f : X → Obj.{u}} : Term V f → Term V (fun t : X × Obj.{u} => f t.1)
  | param {X : Type (u+2)} {a} : a ∈ V → Term V (fun _ : X => a)
  | pair {X} {a b : X → Obj.{u}} : Term V a → Term V b → Term V (fun x => pairSet (a x) (b x))

inductive Formula (V : Obj.{u}) : {X : Type (u+2)} → (X → Prop) → Prop
  | mem {X} {a b : X → Obj.{u}} : Term V a → Term V b → Formula V (fun x => a x ∈ b x)
  | eq {X} {a b : X → Obj.{u}} : Term V a → Term V b → Formula V (fun x => (a x).Equiv (b x))
  | conj {X} {p q : X → Prop} : Formula V p → Formula V q → Formula V (fun x => p x ∧ q x)
  | disj {X} {p q : X → Prop} : Formula V p → Formula V q → Formula V (fun x => p x ∨ q x)
  | imp {X} {p q : X → Prop} : Formula V p → Formula V q → Formula V (fun x => p x → q x)
  | neg {X} {p : X → Prop} : Formula V p → Formula V (fun x => ¬p x)
  | some {X} {a : X → Obj.{u}} {p : X → Obj.{u} → Prop} :
      Term V a → Formula V (fun t : X × Obj.{u} => p t.1 t.2) →
        Formula V (fun x => ∃ y ∈ a x, p x y)
  | every {X} {a : X → Obj.{u}} {p : X → Obj.{u} → Prop} :
      Term V a → Formula V (fun t : X × Obj.{u} => p t.1 t.2) →
        Formula V (fun x => ∀ y ∈ a x, p x y)

theorem Term.first : Term V (@Prod.fst Obj.{u} Obj.{u}) := .lift .root

macro "ground_formula" : tactic =>
  `(tactic| repeat' first
    | apply Formula.every | apply Formula.some | apply Formula.mem | apply Formula.eq | apply Formula.conj | apply Formula.disj | apply Formula.neg | apply Formula.imp | apply Term.pair | apply Term.root | apply Term.here | apply Term.first | apply Term.param; assumption
    | exact (.lift .here)
    | exact (.lift .root)
    | exact (.lift (.lift .here))
    | exact (.lift (.lift .root))
    | exact (.lift (.lift (.lift .here)))
    | exact (.lift (.lift (.lift .root)))
    | exact (.lift (.lift (.lift (.lift .here))))
    | exact (.lift (.lift (.lift (.lift .root))))
    | exact (.lift (.lift (.lift (.lift (.lift .here)))))
    | exact (.lift (.lift (.lift (.lift (.lift .root)))))
    | exact (.lift (.lift (.lift (.lift (.lift (.lift .here))))))
    | exact (.lift (.lift (.lift (.lift (.lift (.lift .root))))))
    | exact (.lift (.lift (.lift (.lift (.lift (.lift (.lift .here)))))))
    | exact (.lift (.lift (.lift (.lift (.lift (.lift (.lift .root)))))))
    | exact (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift .here))))))))
    | exact (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift .root))))))))
    | exact (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift .here)))))))))
    | exact (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift .root)))))))))
    | exact (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift .here))))))))))
    | exact (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift .root))))))))))
    | exact (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift .here)))))))))))
    | exact (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift .root)))))))))))
    | exact (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift .here))))))))))))
    | exact (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift .root))))))))))))
    | exact (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift .here)))))))))))))
    | exact (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift (.lift .root)))))))))))))
    )

structure Ground (V : Obj.{u}) : Prop where
  trans : Trans V
  pair : ∀ ⦃a b⦄, a ∈ V → b ∈ V → ({a,b} : Obj.{u}) ∈ V
  union : ∀ ⦃a⦄, a ∈ V → ∃ u ∈ V, ∀ x, x ∈ u ↔ ∃ y ∈ a, x ∈ y
  product : ∀ ⦃a b⦄, a ∈ V → b ∈ V → ∃ p ∈ V, ∀ z, z ∈ p ↔
    ∃ x ∈ a, ∃ y ∈ b, z.Equiv (pairSet x y)
  power : ∀ ⦃a⦄, a ∈ V → ∃ p ∈ V, FullSubsets V a p
  cover : ∀ ⦃a⦄, a ∈ V → ∃ T ∈ V, Trans T ∧ a ∈ T
  sep : ∀ ⦃a⦄, a ∈ V → ∀ f : Obj.{u} → Prop, Formula V f →
    ∃ s ∈ V, ∀ x, x ∈ s ↔ x ∈ a ∧ f x
  replace : ∀ ⦃a⦄, a ∈ V → ∀ f : Obj.{u} → Obj.{u} → Prop,
    Formula V (fun t : Obj.{u} × Obj.{u} => f t.1 t.2) →
    (∀ x ∈ a, ∃ y ∈ V, f x y ∧ ∀ z ∈ V, f x z → y.Equiv z) →
      ∃ s ∈ V, ∀ y ∈ V, y ∈ s ↔ ∃ x ∈ a, f x y

theorem Ground.single (d : Ground V) (h : a ∈ V) : ({a} : Obj.{u}) ∈ V := by
  apply (PSet.Mem.congr_left (y := ({a,a} : Obj.{u})) ?_).mpr (d.pair h h)
  apply PSet.Mem.ext
  intro x
  rw [PSet.mem_singleton,PSet.mem_pair,or_self]

theorem Ground.ordered (d : Ground V) (ha : a ∈ V) (hb : b ∈ V) : pairSet a b ∈ V :=
  d.pair (d.single ha) (d.pair ha hb)

theorem Ground.adjoin (d : Ground V) (ha : a ∈ V) (hb : b ∈ V) :
    ∃ s ∈ V, ∀ z, z ∈ s ↔ z ∈ a ∨ z.Equiv b := by
  obtain ⟨s,hs,h⟩ := d.union (d.pair ha (d.single hb))
  refine ⟨s,hs,fun z => (h z).trans ?_⟩
  constructor
  · rintro ⟨x,hx,hz⟩
    rcases PSet.mem_pair.mp hx with e|e
    · exact .inl ((PSet.Mem.congr_right e).mp hz)
    · exact .inr (PSet.mem_singleton.mp ((PSet.Mem.congr_right e).mp hz))
  · rintro (hz|e)
    · exact ⟨_,PSet.mem_pair.mpr (.inl (.refl _)),hz⟩
    · exact ⟨_,PSet.mem_pair.mpr (.inr (.refl _)),PSet.mem_singleton.mpr e⟩

end IU1794.Extension.Internal.Ordinary.Total
end
