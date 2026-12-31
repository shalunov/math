import CohenInternal.Decoder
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

theorem dense_inter (ad : AD M) (d : ChoiceDef M P)
    (u : ∀ i, ∃ B : Real M, Dense B ∧ ∀ g, AllOpen B g → P i g) :
    ∃ B : Real M, Dense B ∧ ∀ g, AllOpen B g → ∀ i, P i g := by
  let F (i : N M) (B : Real M) := Dense B ∧ ∀ g, AllOpen B g → P i g
  have w : ChoiceDef M F := by
    intro Γ C I X i b
    apply D.and (denseD b)
    apply allR
    let g := RV.view (V.last C)
    exact (allOpenD b.up g).imp (d i.up g)
  obtain ⟨K,h⟩ := real_choice ad w u
  let f := Num.norm (V.root M)
  obtain ⟨B,t⟩ := mark_set (fun j a => Mark (entry M K (lo j)) (hi j) a)
    (markD (entryD (V.const _) f.lo.lo) f.lo.hi f.hi)
  refine ⟨B,?_,fun g v i => (h i).2 g ?_⟩
  · intro j a
    obtain ⟨x,m,p,b,y⟩ := (h (lo j)).1 (hi j) a
    exact ⟨x,m,p,(t _ _).mpr b,y⟩
  intro j
  obtain ⟨p,b,y⟩ := v (cp i j)
  exact ⟨p,by simpa only [t,lo_cp,hi_cp] using b,y⟩

theorem Draw.countable (ad : AD M) (d : ChoiceDef M P) (v : ∀ j, Draw W i (P j)) :
    Draw W i (fun r => ∀ j, P j r) := by
  refine ⟨fun e k => ?_,fun e => dense_inter ad d (fun j => (v j).2 e)⟩
  have h : ChoiceDef M (fun j r => ¬P j r) := fun j r => (d j r).neg
  apply (thin_sum (k:=k) ad h (fun j => (v j).1 e _)).sub
  exact fun _ u => not_forall.mp u

def Family (M : Model.{u}) (E : N M → M.obj → Prop) :=
  ∀ {Γ : Type u} {C : Ctx M Γ} {I : Γ → N M} {F : Γ → M.obj},
    Num C I → V C F → D C (fun γ => E (I γ) (F γ))

variable {Y : N M → M.obj → Prop}

/-- Membership in the largest set of nodes for the j-th event.
By taking all witnesses here, no choice of trees is needed. -/
def Allowed (W : Real M) (n : N M) (Y : N M → M.obj → Prop) (j i : N M) (T : M.obj) :=
  ∃ K : M.obj, M.mem T (cut K i) ∧
    (∀ l, l < n → ∀ U, M.mem U (cut K l) →
      Draw W l (fun r => M.mem (push U l r) (cut K (S l)))) ∧
    ∀ U, M.mem U (cut K n) → Y j U

theorem allowedD (W : Real M) (n : N M) (d : Family M Y)
    (j : Num C J) (i : Num C I) (t : V C F) :
    D C (fun z => Allowed W n Y (J z) (I z) (F z)) := by
  apply D.ex
  let k := V.last C
  apply D.and (t.up.mem (cutD k i.up))
  apply D.and
  · apply D.allN
    let l := Num.norm (V.last C.up)
    apply D.imp (l.lt (Num.const n))
    apply D.all
    let u := V.last C.up.up
    exact (u.mem (cutD k.up.up l.up)).imp (childrenD W l.up u (cutD k.up.up l.up.s))
  apply D.all
  let u := V.last C.up
  exact (u.mem (cutD k.up (Num.const n))).imp (d j.up.up u)

theorem Allowed.children (v : Allowed W n Y j i T) (h : i < n) :
    Draw W i (fun r => Allowed W n Y j (S i) (push T i r)) := by
  obtain ⟨K,a,b,c⟩ := v
  exact (b i h _ a).mono fun _ e => ⟨K,e,b,c⟩

end CohenWords.Internal
