import CohenInternal.Consequence
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

theorem combine_dense (u : Dense X) (v : Dense Y) : ∃ B : Real M, Dense B ∧
    ∀ x, AllOpen B x → AllOpen X x ∧ AllOpen Y x := by
  let P (i w : N M) := (lo i = 0 ∧ Mark X (hi i) w) ∨ (lo i ≠ 0 ∧ Mark Y (hi i) w)
  let j := Num.norm (V.root M)
  let b := j.lo.lo.eq (Num.const 0)
  obtain ⟨B,t⟩ := mark_set P ((b.and (markD (RV.const X) j.lo.hi j.hi)).or
    (b.neg.and (markD (RV.const Y) j.lo.hi j.hi)))
  refine ⟨B,?_,?_⟩
  · intro i w
    by_cases e : lo i = 0
    · obtain ⟨x,a,z,c,d⟩ := u (hi i) w
      exact ⟨x,a,z,(t _ _).mpr (.inl ⟨e,c⟩),d⟩
    obtain ⟨x,a,z,c,d⟩ := v (hi i) w
    exact ⟨x,a,z,(t _ _).mpr (.inr ⟨e,c⟩),d⟩
  intro x g
  constructor
  · intro i
    obtain ⟨w,h,k⟩ := g (cp 0 i)
    exact ⟨w,by simpa [t,P] using h,k⟩
  intro i
  obtain ⟨w,h,k⟩ := g (cp 1 i)
  exact ⟨w,by simpa [t,P,nz] using h,k⟩

theorem Draw.both (u : Draw W i P₁) (v : Draw W i Q₁) :
    Draw W i (fun r => P₁ r ∧ Q₁ r) := by
  constructor
  · intro l k
    apply ((u.1 l (S k)).either (v.1 l (S k))).sub
    intro x h
    by_cases e : P₁ x
    · exact .inr fun t => h ⟨e,t⟩
    exact .inl e
  intro c
  obtain ⟨X,a,t⟩ := u.2 c
  obtain ⟨Y,b,k⟩ := v.2 c
  obtain ⟨B,d,h⟩ := combine_dense a b
  exact ⟨B,d,fun x y => ⟨t _ (h x y).1,k _ (h x y).2⟩⟩

def cap (M : Model.{u}) (x y : M.obj) :=
  pick M.empty (fun z => ∀ u, M.mem u z ↔ M.mem u x ∧ M.mem u y)

theorem capD (a : V C F) (b : V C K) :
    V C (fun v => cap M (F v) (K v)) := by
  apply V.pick (V.const _)
  apply D.all
  let z := V.last C.up
  exact (z.mem (V.last C).up).iff ((z.mem a.up.up).and (z.mem b.up.up))

theorem cap_iff (x y z : M.obj) : M.mem z (cap M x y) ↔ M.mem z x ∧ M.mem z y := by
  obtain ⟨U,t⟩ := sep x ((V.root M).mem (V.const y))
  have e : cap M x y = U := pick_spec t fun _ g => M.ext _ _ fun u => (g u).trans (t u).symm
  rw [e,t]

theorem Full.both (u : Full W n E) (v : Full W n E') :
    Full W n (fun T => E T ∧ E' T) := by
  obtain ⟨H,a,b,c⟩ := u
  obtain ⟨K,d,e,f⟩ := v
  let j := Num.norm (V.root M)
  obtain ⟨U,l⟩ := seq_exists M (f:=fun i => cap M (cut H i) (cut K i))
    (capD (cutD (V.const H) j) (cutD (V.const K) j))
  have w (i : N M) (T) : M.mem T (cut U i) ↔ M.mem T (cut H i) ∧ M.mem T (cut K i) := by
    rw [cut,l,cap_iff]
  refine ⟨U,(w _ _).mpr ⟨a,d⟩,fun i t T g => ?_,fun T g =>
    ⟨c _ ((w n T).mp g).1,f _ ((w n T).mp g).2⟩⟩
  obtain ⟨x,y⟩ := (w _ _).mp g
  exact ((b i t T x).both (e i t T y)).mono fun _ => (w _ _).mpr

end CohenWords.Internal
