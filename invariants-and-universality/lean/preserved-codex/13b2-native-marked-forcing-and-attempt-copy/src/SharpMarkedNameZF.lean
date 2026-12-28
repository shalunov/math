import SharpMarkedNameOrdinals
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj} {B : V.obj}

structure SharpActualInnerZF (E : ZFCModel.{0}) (I : E.obj → Prop) : Prop where
  transitive : ∀ x y, I x → E.mem y x → I y
  zero : I E.empty
  pair : ∀ x y, I x → I y → I (E.pair x y)
  union : ∀ x, I x → I (E.sUnion x)
  ordinals : ∀ x, E.Ordinal x → I x
  ext : ∀ x y, I x → I y → (∀ z, I z → (E.mem z x ↔ E.mem z y)) → x = y
  power : ∀ x, I x → ∃ y, I y ∧ ∀ z, E.mem z y ↔ I z ∧ E.sub z x
  foundation : ∀ x, I x → x ≠ E.empty → ∃ y, I y ∧ E.mem y x ∧ ∀ z, E.mem z y → ¬ E.mem z x
  sep : ∀ (x : E.obj), I x → ∀ (s : Nat → E.obj), (∀ n, I (s n)) → ∀ f : Formula,
    ∃ y, I y ∧ ∀ z, E.mem z y ↔ E.mem z x ∧ sharpClassSat E.mem I (push z s) f
  repl : ∀ (x : E.obj), I x → ∀ (s : Nat → E.obj), (∀ n, I (s n)) → ∀ f : Formula,
    (∀ a b c, E.mem a x → I b → I c → sharpClassSat E.mem I (push b (push a s)) f →
      sharpClassSat E.mem I (push c (push a s)) f → b = c) →
      ∃ y, I y ∧ ∀ z, E.mem z y ↔ I z ∧
        ∃ a, E.mem a x ∧ sharpClassSat E.mem I (push z (push a s)) f

theorem sharp_marked_name_image_ZF (M : Presentation O) (g : Generic O S)
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges) :
    SharpActualInnerZF (extension M g) (sharpMarkedGenericImage M g B) := by
  let E := extension M g
  let I := sharpMarkedGenericImage M g B
  have trans (x y : E.obj) (hx : I x) (hy : E.mem y x) :=
    sharp_marked_generic_image_transitive M g B hx hy
  have env (s : Nat → E.obj) (sc : ∀ n, I (s n)) :
      ∃ t : Nat → V.obj, (∀ n, sharpLiteralConstructible V B (t n)) ∧ s = g.name ∘ t := by
    let t : Nat → V.obj := fun i => Classical.choose (sc i)
    refine ⟨t,fun i => (Classical.choose_spec (sc i)).1,?_⟩
    funext i
    exact (Classical.choose_spec (sc i)).2.symm
  refine ⟨trans,sharp_marked_name_image_empty M g (B := B),
    fun _ _ => sharp_marked_name_image_pair M g pc lc,
    fun _ => sharp_marked_name_image_union M g pc lc,
    fun _ => sharp_marked_name_image_all_original_ordinals M g pc,?_,?_,?_,?_,?_⟩
  · intro x y xc yc h
    apply E.laws.ext
    intro z
    exact ⟨fun a => (h z (trans x z xc a)).mp a,fun b => (h z (trans y z yc b)).mpr b⟩
  · rintro x ⟨τ,tc,rfl⟩
    obtain ⟨π,πc,hπ⟩ := sharp_marked_original_name_image_relative_power M g pc lc tc
    exact ⟨g.name π,⟨π,πc,rfl⟩,hπ⟩
  · intro x xc ne
    obtain ⟨y,yx,ymin⟩ := E.laws.foundation x ne
    exact ⟨y,trans x y xc yx,yx,ymin⟩
  · rintro x ⟨τ,tc,rfl⟩ s sc f
    obtain ⟨t,tc',rfl⟩ := env s sc
    obtain ⟨ρ,ρc,hr⟩ := sharp_marked_original_name_image_separation M g pc lc tc t tc' f
    exact ⟨g.name ρ,⟨ρ,ρc,rfl⟩,hr⟩
  · rintro x ⟨τ,tc,rfl⟩ s sc f funn
    obtain ⟨t,tc',rfl⟩ := env s sc
    obtain ⟨ρ,ρc,hr⟩ := sharp_marked_name_image_replacement M g pc lc tc t tc' f funn
    exact ⟨g.name ρ,⟨ρ,ρc,rfl⟩,hr⟩

end IU13B2.Dyadic.InternalTree.Loom
