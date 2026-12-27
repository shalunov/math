import YuProgram

/-! The exact degree-indexed family of a degree-invariant field. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8114.Program
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {x : Γ → Real M} {f : Real M → Real M}

def Invariant (f : Real M → Real M) :=
  ∀ a b, degree a = degree b → degree (f a) = degree (f b)

theorem classes (hf : Field (fun x => (f x).v)) (hi : Invariant f) :
    ∃ F : M.obj, (∀ z, M.mem z F ↔ ∃ a r : Real M,
      z = M.ordered (degree a) r.v ∧ degree (f a) = degree r) ∧
      ∀ a r, Member M F a r ↔ degree (f a) = degree r := by
  let R := M.power M.omega
  let B := M.sUnion (M.pair (M.power R) R)
  let Q := fun z => ∃ a r : Real M, z = M.ordered (degree a) r.v ∧ degree (f a) = degree r
  have d : D (base M) Q := by
    apply D.exR; apply D.exR
    let a := (RV.view (V.last (base M))).up
    let r := RV.view (V.last (base M).up)
    have v : RV (base M).up.up (fun z => f (view M z.1.2)) := hf.graph a
    exact ((V.root M).up.up.eq ((V.degree a).ord r.v)).and ((V.degree v).eq (V.degree r))
  obtain ⟨F,w⟩ := sep (M.power (M.power B)) d
  have t (z) : M.mem z F ↔ Q z := by
    rw [w]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨a,r,rfl,_⟩ := h
    apply pair_bound
    · apply (M.union_spec _ _).mpr
      refine ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),(M.power_spec _ _).mpr ?_⟩
      intro y p
      obtain ⟨b,rfl,_⟩ := (degree_spec a y).mp p
      exact (M.power_spec _ _).mpr b.sub
    exact (M.union_spec _ _).mpr ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),
      (M.power_spec _ _).mpr r.sub⟩
  refine ⟨F,t,fun a r => ?_⟩
  rw [Member,t]
  refine ⟨?_,fun h => ⟨_,_,rfl,h⟩⟩
  rintro ⟨b,s,e,h⟩
  obtain ⟨u,v⟩ := op_inj (M:=M) e
  rw [hi _ _ u,Real.ext v]
  exact h

def after (c x : Real M) := jump (join x c)
def candidate (f : Real M → Real M) (c x : Real M) := first x (f (after c x))

theorem after_invariant (c : Real M) : Invariant (after c) := by
  intro a b h
  obtain ⟨p,q⟩ := (degree_eq a b).mp h
  exact (degree_eq _ _).mpr ⟨jump_mono (join_le (p.trans (join_l b c)) (join_r _ _)),
    jump_mono (join_le (q.trans (join_l a c)) (join_r _ _))⟩

theorem candidate_field (hf : Field (fun x => (f x).v)) (c : Real M) :
    Field (fun x => (candidate f c x).v) := by
  let a := RV.view (V.root M)
  have v : RV (base M) (fun z => f (after c (view M z))) :=
    hf.graph (jumpD (a.join (RV.const c)))
  obtain ⟨G,w⟩ := replace (M.power M.omega) ((V.root M).ord (firstD a v).v)
  refine ⟨G,fun z => (w _).trans ⟨?_,?_⟩⟩
  · rintro ⟨b,m,rfl⟩
    let r : Real M := ⟨b,(M.power_spec _ _).mp m⟩
    exact ⟨r,by change M.ordered r.v (candidate f c (view M r.v)).v = _; rw [view_eq]⟩
  rintro ⟨x,rfl⟩
  exact ⟨x.v,(M.power_spec _ _).mpr x.sub,by rw [view_eq]; rfl⟩

theorem relative_layer (x c : Real M) :
    ∃ U, CE x U ∧ Admissible (after c x) U ∧ Cap U 1 1 ∧
      ∀ r, ¬OpenAt U 0 r → MartinLof x r := by
  obtain ⟨U,h,⟨_,g,d,e⟩,b,z⟩ := one_jump x
  have t : TLe (jump x) (after c x) := jump_mono (join_l _ _)
  refine ⟨U,h,⟨?_,g,Computes.trans t d,e⟩,b,z⟩
  obtain ⟨p,u,v⟩ := h
  exact ⟨p,Computes.trans ((le_jump x).trans t) u,v⟩

end IU8114.Program
