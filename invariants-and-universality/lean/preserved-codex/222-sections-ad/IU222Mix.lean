import IU222Inner
import IU221Product
/- Split the sites of a single internal tape by an arbitrary definable mask.
On every internal word level the map (x,y) ↦ (mix x y, mix y x) is its own
inverse. Double counting bounds the number of large sections of a small
test. Conversely, split into large sections and the remaining contribution
to get a lower bound for large sections of a large test. -/
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Dyadic
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M} {i j : Γ → N M}
variable {I J U e : M.obj}

variable {D₀ : N M → Prop} {s t r v : Real M} {n k b : N M}
def mix (D₀ : N M → Prop) (s r : Real M) :=
  tape (fun i => if D₀ i then bit s i else bit r i)

theorem mixD (d : LocalPred M D₀) : MapD M (mix D₀) := by
  intro Γ A x y a z
  apply FnV.tape
  let w := Num.norm (V.last A)
  exact Num.cond (d w) (bitD a.up w) (bitD z.up w)

theorem mix_bit (d : LocalPred M D₀) (s r : Real M) (i : N M) :
    bit (mix D₀ s r) i = if D₀ i then bit s i else bit r i := by
  have a : Inside (fun j => if D₀ j then bit s j else bit r j) :=
    graph_exists (Num.cond (d (Num.norm (V.root _))) (by jl) (by jl))
  rw [mix,a.bit_tape]
  split <;> exact bit_bool _ _

theorem mix_move (d : LocalPred M D₀) (a : Agree s t n) (c : Agree r v n) :
    Agree (mix D₀ s r) (mix D₀ t v) n :=
  fun i hi => by rw [mix_bit d,mix_bit d,a i hi,c i hi]

theorem mix_twice (d : LocalPred M D₀) (s t : Real M) :
    mix D₀ (mix D₀ s t) (mix D₀ t s) = s := by
  apply Real.by_bit; intro i
  simp only [mix_bit d]; split <;> rfl

theorem mix_inj (d : LocalPred M D₀)
    (a : Agree (mix D₀ s r) (mix D₀ t v) n)
    (c : Agree (mix D₀ r s) (mix D₀ v t) n) : Agree s t n ∧ Agree r v n := by
  exact ⟨by simpa only [mix_twice d] using mix_move d a c,
    by simpa only [mix_twice d] using mix_move d c a⟩

theorem sample_mix (h : Numbered M I e) (u : M.sub J I) (c : Complement M I J U)
    (s t : Real M) :
    sample I e (mix (Used M J e) s t) = splice M I J (sample J e s) (sample U e t) := by
  refine rows_eq (sample_rows _ _ _) (spliced _ _ _ _ _) (fun z hz => Real.by_bit fun j => ?_)
  rw [sample_bit hz,mix_bit (usedD _ _),splice_at hz]
  by_cases p : M.mem z J
  · rw [ite_eq_left p,sample_bit p,ite_eq_left (show Used M J e (cp (serial M e z) j)
      from ⟨z,p,j,rfl⟩)]
  rw [ite_eq_right p,sample_at ((c z).mpr ⟨hz,p⟩),stripe_bit,ite_eq_right]
  rintro ⟨w,hw,k,r⟩
  exact p ((site_inj h hz (u w hw) r).1.symm ▸ hw)

def thick (D₀ : N M → Prop) (P : Real M → Prop) (b n : N M) (s : Real M) :=
  pow n < stretch (size (fun t => P (mix D₀ s t)) n) b

variable {P : Real M → Prop} {F : N M → Real M → Prop}

theorem thickD (d : LocalPred M D₀) (f : ChoiceDef M F) (b : N M) :
    ChoiceDef M (fun n => thick D₀ (F n) b n) := by
  intro Γ A i x a t
  let z := size_param (P:=fun v y => F (i v) (mix D₀ (x v) y)) a
    (f a.up.up (mixD d t.up.up (RV.view (V.last _))))
  exact (stretchD (Num.const _) a).lt (stretchD z (Num.const _))

theorem thickR (d : LocalPred M D₀) (f : Region M P) (b n : N M) :
    Region M (thick D₀ P b n) :=
  fun r => thickD (F:=fun _ => P) d (fun _ t => f t) b (Num.const n) r

theorem thickL (d : LocalPred M D₀) (l : Local n P) (b : N M) :
    Local n (thick D₀ P b n) := by
  intro s t e
  have q : (fun v => P (mix D₀ s v)) = (fun v => P (mix D₀ t v)) :=
    funext fun _ => propext ⟨l _ _ (mix_move d e (fun _ _ => rfl)),
      l _ _ (mix_move d (rev e) (fun _ _ => rfl))⟩
  unfold thick; rw [q]; exact id

theorem thick_mix (d : LocalPred M D₀) (s t : Real M) :
    thick D₀ P b n (mix D₀ s t) ↔ thick D₀ P b n s := by
  have e (v) : mix D₀ (mix D₀ s t) v = mix D₀ s v := by
    apply Real.by_bit; intro i; simp only [mix_bit d]; split <;> rfl
  simp only [thick,e]

theorem forward_count (ad : AD M) (d : LocalPred M D₀) (p : Region M P)
    (l : Local n P) (c : stretch (size P n) (plus k b) ≤ pow n) :
    stretch (size (thick D₀ P b n) n) k ≤ pow n := by
  have z := average (B:=thick D₀ P b n) (n:=n) (b:=b) (k:=plus k b)
    (P:=fun x y => P (mix D₀ x y)) (Q:=fun _ => P)
    (L:=fun x y => mix D₀ y x) (R:=mix D₀) ad (thickR d p _ _) (thickL d l _)
    (fun x y => p (mixD d x y)) (fun _ y => p y)
    (fun _ _ _ a => l _ _ (mix_move d (fun _ _ => rfl) a))
    (fun _ a => .inr a) (fun _ => c) (fun x y => mixD d y x) (mixD d)
    (fun _ _ _ _ v _ => v)
    (fun _ _ _ _ a r => mix_inj d r a)
  rw [stretch_assoc] at z
  exact cancel_stretch z

theorem backward_count (ad : AD M) (d : LocalPred M D₀) (p : Region M P)
    (l : Local n P) (big : pow n < stretch (size P n) b) :
    pow n < stretch (size (thick D₀ P (S b) n) n) (S b) := by
  let H := thick D₀ P (S b) n
  let T := fun x => P x ∧ ¬ H x
  have dr : Region M H := thickR d p _ _
  have dl : Local n H := thickL d l _
  have tr : Region M T := fun x => (p x).and (dr x).neg
  have tl : Local n T := fun _ _ a t => ⟨l _ _ a t.1,dl.neg _ _ a t.2⟩
  have u (z) : stretch (size (fun y => T (mix D₀ z y)) n) (S b) ≤ pow n := by
    by_cases h : H z
    · have e : ∀ w, ¬slice (fun y => T (mix D₀ z y)) n w := by
        rintro _ ⟨y,_,_,q⟩; exact q ((thick_mix d z y).mpr h)
      rw [size,(Card.zero e).value,zero_stretch]
      exact zle _
    exact ll (stretch_mono _ (size_mono
      (P:=fun y => T (mix D₀ z y)) (Q:=fun y => P (mix D₀ z y))
      (fun y => tr (mixD d (RV.const _) y)) (fun y => p (mixD d (RV.const _) y))
      n (fun _ => And.left))) ((total _ _).resolve_right h)
  have z := average (B:=T) (n:=n) (b:=0) (k:=S b)
    (P:=fun _ _ => True) (Q:=fun x y => T (mix D₀ x y))
    (L:=mix D₀) (R:=fun x y => mix D₀ y x) ad tr tl
    (by intro Γ A x y _ _; exact ((Num.const (A:=A) (0:N M)).eq
      (Num.const _)).congr (fun _ => iff_of_true rfl trivial))
    (fun x y => tr (mixD d x y)) (fun _ _ _ _ => id)
    (fun _ _ => by rw [size_all,stretch_zero]; exact refl _) u
    (mixD d) (fun x y => mixD d y x)
    (fun x y v h _ a => tl x _ (by simpa only [mix_twice d] using mix_move d a (show Agree (mix D₀ y x) (mix D₀ y x) n from fun _ _ => rfl)) h)
    (fun _ _ _ _ a r => mix_inj d a r)
  rw [stretch_zero] at z
  apply (total _ _).resolve_left
  intro no
  apply nlt _ big
  have eq : size (fun x => H x ∨ T x) n = plus (size H n) (size T n) :=
    size_add dr tr dl (fun _ a t => t.2 a) (fun _ => Iff.rfl)
  have le := size_mono p (Q:=fun x => H x ∨ T x) (fun x => (dr x).or (tr x)) n
    (fun x v => if h : H x then .inl h else .inr ⟨v,h⟩)
  rw [eq] at le
  exact ll (stretch_mono _ le) (plus_bound no z)

end IU222FO.Dyadic
