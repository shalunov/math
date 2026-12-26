import Problems1645
import UniformArrayBitsExact

/-! Countable packing in the extension. We use the public bit request
pointwise at the Boolean cuts, then store the common positive condition
and the countably many partition labels in a single ground label. No
ground injection of κ into the ground reals is assumed. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal IU1631 IU1632 IU.Root.Packing
open scoped Classical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {a κ : Cardinal.{u}} {r : ℕ}

def Separated (C : Color κ → Color.{u} ℵ₀ → B) : Prop :=
  ∀ p : B, ⊥ < p → ∀ x y, (∀ n, p ⊓ C x n = p ⊓ C y n) → x = y

namespace Pack
variable (k : Fin r) (ha : ℵ₀ ≤ a) (C : Color κ → Color.{u} ℵ₀ → B)

def cut (b : B) (c : Color κ) (n : Color.{u} ℵ₀) : Bitslot.{u} := ⟨decide (b ≤ C c n)⟩

def query (A : (Axis.{u} r → Color a) → Color κ) (x : Axis.{u} r → Color a) : B :=
  ⨆ b : B, if (requestBits k (bitAxisTag ha ha) (cut C b)
    (fun z => A (fun i => z i.down)) (fun j => x ⟨j⟩)).down then b else ⊥

def tagged (i : Axis.{u} r) (x : Color a) (n : Color.{u} ℵ₀) : Color a :=
  if i.down = k then bitAxisTag ha ha (x,n) else x

theorem query_at (A : (Axis.{u} r → Color a) → Color κ)
    (x : Axis.{u} r → Color a) (n : Color.{u} ℵ₀) :
    query k ha C A (fun i => tagged k ha i (x i) n) = C (A x) n := by
  let z : Fin r → Color a := fun j => x ⟨j⟩
  have hu : (fun j => tagged k ha ⟨j⟩ (x ⟨j⟩) n) =
      Function.update z k (bitAxisTag ha ha (z k,n)) := by
    funext j
    by_cases e : j = k
    · subst j
      simp [tagged,z]
    · simp [tagged,z,e]
  unfold query
  simp only [hu, requestBits_test, cut, decide_eq_true_eq]
  exact le_antisymm (iSup_le fun b => by split <;> first | assumption | exact bot_le)
    (le_iSup_of_le (C (A x) n) (by simp [z]))

abbrev Payload (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) :=
  B × (Color.{u} ℵ₀ → Val B κ)

theorem payloadSize (hk : ℵ₀ ≤ κ) (hs : #B ≤ κ) (hc : #(Val B κ) = κ)
    (hp : κ ^ ℵ₀ = κ) : #(Payload B κ) ≤ #(Color κ) := by
  simp only [Payload,mk_prod,mk_arrow,lift_id,hc,mk_ord_toType,hp]
  exact (mul_le_mul' hs le_rfl).trans_eq (mul_eq_self hk)

variable (E : Payload B κ ↪ Color κ) (H : BitHost B (Axis.{u} r) κ)

def reads (z : Axis.{u} r → Color κ) (c : Color κ) : Prop :=
  ∃ q : B, ⊥ < q ∧ ∃ v : Axis.{u} r → Color.{u} ℵ₀ → Val B κ,
    (∀ i, z i = E (q, v i)) ∧ ∀ n, q ⊓ H.run (fun i => v i n) = q ⊓ C c n

theorem unique (k : Fin r) (h : Separated C)
    {z : Axis.{u} r → Color κ} {c d : Color κ}
    (hc : reads C E H z c) (hd : reads C E H z d) : c = d := by
  obtain ⟨q,hq,v,hv,hc⟩ := hc
  obtain ⟨p,_,w,hw,hd⟩ := hd
  have eq (i) := E.injective ((hv i).symm.trans (hw i))
  have eqp : q = p := congrArg Prod.fst (eq ⟨k⟩)
  have eqw : v = w := funext fun i => congrArg Prod.snd (eq i)
  subst p w
  exact h q hq _ _ fun n => (hc n).symm.trans (hd n)

def unpack (d : Color κ) (z : Axis.{u} r → Color κ) : Color κ :=
  if h : ∃ c, reads C E H z c then h.choose else d

theorem unpack_at (k : Fin r) (h : Separated C) (d : Color κ)
    {z : Axis.{u} r → Color κ} {c : Color κ} (he : reads C E H z c) :
    c = unpack C E H d z := by
  unfold unpack
  split
  · rename_i hx
    exact unique C E H k h he hx.choose_spec
  · rename_i hx
    exact (hx ⟨c,he⟩).elim

end Pack

open Pack in
theorem countablePacking (k : Fin r) (ha : ℵ₀ ≤ a) (hk : ℵ₀ ≤ κ)
    (hs : #B ≤ κ) (hc : #(Val B κ) = κ) (hp : κ ^ ℵ₀ = κ)
    (C : Color κ → Color.{u} ℵ₀ → B) (hC : Separated C)
    {τ : Ordinal.{u}} {p : B} (hpos : ⊥ < p)
    (hl : (bits B (Axis.{u} r) a κ).Cover τ p) :
    ∃ L : τ.ToType → (Axis.{u} r → Color κ) → Color κ,
      ∀ A : (Axis.{u} r → Color a) → Color κ, ∃ (j : τ.ToType)
        (f : Axis.{u} r → Color a → Color κ), ∀ x, A x = L j (fun i => f i (x i)) := by
  obtain ⟨E⟩ := (Cardinal.le_def _ _).mp (payloadSize hk hs hc hp)
  obtain ⟨L,_,hL⟩ := hl
  refine ⟨fun j => unpack C E (L j) (zeroColor hk), fun A => ?_⟩
  obtain ⟨q,hq,_,j,f,hf⟩ := hL p hpos le_rfl (query k ha C A) trivial
  refine ⟨j,fun i x => E (q, fun n => f i (tagged k ha i x n)),fun x => ?_⟩
  apply unpack_at C E (L j) k hC
  refine ⟨q,hq,fun i n => f i (tagged k ha i (x i) n),fun _ => rfl,fun n => ?_⟩
  exact (hf (fun i => tagged k ha i (x i) n)).trans (congrArg (q ⊓ ·) (query_at k ha C A x n))

end IU1645
end
#print axioms IU1645.Pack.query_at
#print axioms IU1645.countablePacking
