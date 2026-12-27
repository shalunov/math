import I8111Collection

/-! From the actual internal well-ordering principle to a sequence of dependent choices, even when the range of the formula has no advance set bound. -/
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


theorem bounded (d : RelationD M R) (x : M.obj) :
    ∃ B, M.mem x B ∧ ∀ z, M.mem z B → (∃ y, R z y) → ∃ y, M.mem y B ∧ R z y := by
  let φ := fun A => M.sUnion (image M A (pool M R))
  have v : FunctionD M φ := fun h => (imageD (F:=fun _ => pool M R) h (poolD d (V.last _))).su
  obtain ⟨A,e,g⟩ := orbit_bound v (M.singleton x)
  refine ⟨M.sUnion A,(M.union_spec _ _).mpr ⟨_,e,(M.pair_spec _ _ _).mpr (.inl rfl)⟩,?_⟩
  intro z t w
  obtain ⟨a,u,r⟩ := (M.union_spec _ _).mp t
  obtain ⟨y,h,s⟩ := pooled d w
  have b := (image_iff a (poolD d (V.root M)) _).mpr ⟨_,r,rfl⟩
  exact ⟨y,(M.union_spec _ _).mpr ⟨_,g a u,(M.union_spec _ _).mpr ⟨_,b,h⟩⟩,s⟩

def best (M : Model.{u}) (R : M.obj → M.obj → Prop) (B L x y : M.obj) :=
  M.mem y B ∧ R x y ∧ ∀ z, M.mem z B → R x z → ¬M.mem (read M L z) (read M L y)

def choose (M : Model.{u}) (R : M.obj → M.obj → Prop) (B L x : M.obj) :=
  pick M.empty (best M R B L x)

theorem bestD (d : RelationD M R) (B L : M.obj) : FunctionD M (choose M R B L) := by
  intro Γ C u a
  apply V.pick (r:=fun i => best M R B L (u i)) (V.const _)
  apply D.and ((V.last _).mem (V.const _))
  apply D.and (d a.up (V.last _))
  apply D.all
  let y := V.last C.up
  exact (y.mem (V.const _)).imp ((d a.up.up y).imp
    ((((V.const L).rd y).mem ((V.const L).rd (V.last C).up)).neg))

theorem choose_mem (d : RelationD M R) (o : M.Ordinal δ)
    (l : M.Map L B δ) (i : M.InjOn L B) (b : ∃ y, M.mem y B ∧ R x y) :
    M.mem (choose M R B L x) B ∧ R x (choose M R B L x) := by
  obtain ⟨A,e⟩ := sep B (d (V.const x) (V.root M))
  obtain ⟨H,j⟩ := replace A ((V.const L).rd (V.root M))
  obtain ⟨y,t⟩ := b
  have u := (j _).mpr ⟨y,(e y).mpr t,rfl⟩
  obtain ⟨_,m,g⟩ := M.foundation H (fun s => M.empty_spec _ (s ▸ u))
  obtain ⟨z,q,rfl⟩ := (j _).mp m
  have a := (e z).mp q
  have v : best M R B L x z :=
    ⟨a.1,a.2,fun _ s r p => g _ p ((j _).mpr ⟨_,(e _).mpr ⟨s,r⟩,rfl⟩)⟩
  have unique (w) (h : best M R B L x w) : w = z := by
    have key (t) (m : M.mem t B) : M.mem (read M L t) δ := by
      rw [map_read l m]; exact (l.2 _ m).1
    rcases o.2.2 _ _ (key _ h.1) (key _ v.1) with p|p|p
    · rw [map_read l h.1,map_read l v.1] at p
      exact i _ _ h.1 v.1 p
    · exact (v.2.2 _ h.1 h.2.1 p).elim
    exact (h.2.2 _ v.1 v.2.1 p).elim
  rw [choose,pick_spec v unique]
  exact a

theorem class_dc (ac : Brief824.Relative.choice M.toSets) {P : M.obj → Prop}
    (p : ∀ {Γ : Type u} {C : Ctx M Γ} {u : Γ → M.obj}, V C u → D C (fun i => P (u i))) (d : RelationD M R) (e : P x)
    (step : ∀ z, P z → ∃ y, R z y ∧ P y) :
    ∃ G, ExactSeq M G ∧ read M G (0 : N M).v = x ∧
      ∀ n : N M, P (read M G n.v) ∧ R (read M G n.v) (read M G (S n).v) := by
  let Rel := fun z y => R z y ∧ P y
  have t : RelationD M Rel := by
    intro Γ C u v a b
    apply D.and (d a b)
    exact p b
  obtain ⟨B,b,l⟩ := bounded t x
  obtain ⟨_,o,L,m,i,_⟩ := ac B
  let F := choose M Rel B L
  have f : FunctionD M F := bestD t B L
  obtain ⟨G,w,a⟩ := exact_seq (f:=iter M F x) (iterD f (V.const x) (Num.norm (V.root M)))
  have good (n : N M) : M.mem (read M G n.v) B ∧ P (read M G n.v) := by
    apply D.ind (r:=fun j => M.mem (read M G j.v) B ∧ P (read M G j.v)) _ _ _ n
    · let g := (V.const G).rd (Num.norm (V.root M)).v
      exact (g.mem (V.const _)).and (p g)
    · rw [a,iter_zero f]; exact ⟨b,e⟩
    intro j h
    have y := choose_mem t o m i (l _ h.1 (step _ h.2))
    rw [a,iter_succ f,← a]
    exact ⟨y.1,y.2.2⟩
  refine ⟨G,w,by rw [a,iter_zero f],fun n => ⟨(good n).2,?_⟩⟩
  have y := choose_mem t o m i (l _ (good n).1 (step _ (good n).2))
  rw [a (S n),iter_succ f,← a]
  exact y.2.1

end IU8111DC.TreeGame.Challenge.Internal
