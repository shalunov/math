import I8111Orbit

/-! Definable set induction on potentially externally ill-founded models. The bounding transitive set comes from a genuine internal orbit. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Internal
universe u
variable {M : Model.{u}}
open Classical
open Reach (ordinalD succ_ord succ_mem below cmp zero_ord)
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T T₀ T₁ : Tree M} {r : Prop} {K : M.obj} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}

variable {R : M.obj → M.obj → Prop} {φ : M.obj → M.obj}
variable {δ ε : M.obj}


def image (M : Model.{u}) (A : M.obj) (φ : M.obj → M.obj) :=
  pick M.empty (fun B => ∀ z, M.mem z B ↔ ∃ x, M.mem x A ∧ z = φ x)

theorem image_iff (A : M.obj) (d : V (base M) φ) (z : M.obj) :
    M.mem z (image M A φ) ↔ ∃ x, M.mem x A ∧ z = φ x := by
  obtain ⟨B,h⟩ := replace A d
  rw [image,pick_spec (p:=fun B => ∀ z, M.mem z B ↔ ∃ x, M.mem x A ∧ z = φ x)
    h (fun _ e => M.ext _ _ (fun z => (e z).trans (h z).symm))]
  exact h z

theorem imageD {F : Γ → M.obj → M.obj} (a : V C u)
    (b : V C.up (fun i => F i.1 i.2)) : V C (fun i => image M (u i) (F i)) := by
  apply V.pick (r:=fun i B => ∀ z, M.mem z B ↔ ∃ x, M.mem x (u i) ∧ z = F i x) (V.const _)
  apply D.all
  apply D.iff ((V.last C.up).mem (V.last C).up)
  apply D.ex
  apply D.and ((V.last C.up.up).mem a.up.up.up)
  apply V.eq (V.last C.up).up
  apply V.pull (r:=fun t : ((Γ × M.obj) × M.obj) × M.obj => (t.1.1.1,t.2)) b
  intro t ht
  rcases ht with rfl|⟨x,hx,rfl⟩
  · exact .inl rfl
  exact .inr ⟨_,.inr ⟨_,.inr ⟨_,hx,rfl⟩,rfl⟩,rfl⟩

theorem orbit_bound (d : FunctionD M φ) (a : M.obj) :
    ∃ B, M.mem a B ∧ ∀ x, M.mem x B → M.mem (φ x) B := by
  obtain ⟨B,t⟩ := replace M.omega (iterD d (V.const a) (Num.norm (V.root M)))
  have m (n : N M) : M.mem (iter M φ a n) B := (t _).mpr ⟨_,n.ok,by rw [asN_v]⟩
  refine ⟨B,by rw [← iter_zero d a]; exact m 0,?_⟩
  intro x h
  obtain ⟨y,_,rfl⟩ := (t _).mp h
  rw [← iter_succ d]
  exact m _

theorem transitive_hull (M : Model.{u}) (x : M.obj) :
    ∃ B, M.isTrans B ∧ M.mem x B := by
  obtain ⟨A,e,d⟩ := orbit_bound (M:=M) (φ:=M.sUnion) (fun t => t.su) (M.singleton x)
  refine ⟨M.sUnion A,?_,(M.union_spec _ _).mpr ⟨_,e,(M.pair_spec _ _ _).mpr (.inl rfl)⟩⟩
  intro y u z v
  obtain ⟨b,t,g⟩ := (M.union_spec _ _).mp u
  exact (M.union_spec _ _).mpr ⟨_,d _ t,(M.union_spec _ _).mpr ⟨_,g,v⟩⟩

theorem induction {P : M.obj → Prop} (d : D (base M) P)
    (step : ∀ x, (∀ y, M.mem y x → P y) → P x) (x : M.obj) : P x := by
  obtain ⟨B,g,h⟩ := transitive_hull M x
  obtain ⟨A,t⟩ := sep B d.neg
  apply not_not.mp
  intro bad
  have e := (t x).mpr ⟨h,bad⟩
  obtain ⟨u,v,k⟩ := M.foundation A (fun w => M.empty_spec _ (w ▸ e))
  obtain ⟨l,r⟩ := (t _).mp v
  exact r (step _ fun y f => not_not.mp fun j => k _ f ((t _).mpr ⟨g _ l _ f,j⟩))

theorem ord_ind {P : M.obj → Prop} (d : D (base M) P)
    (step : ∀ x, M.Ordinal x → (∀ y, M.mem y x → P y) → P x) (o : M.Ordinal δ) : P δ :=
  induction ((ordinalD (V.root M)).imp d)
    (fun x h t => step x t (fun y v => h y v (below t v))) _ o

end IU8111DC.TreeGame.Challenge.Internal
