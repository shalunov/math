import CohenInternal.Parse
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

open Listing.Path (timeD)
variable {x : Γ → Real M}

def Nodes (M : Model.{u}) := M.power (M.power (M.power
  (M.sUnion (M.pair M.omega (M.power M.omega)))))

def Insert (T : M.obj) (i : N M) (r : Real M) (U : M.obj) :=
  ∀ z, M.mem z U ↔ ∃ j : N M, z = M.ordered j.v (if j = i then r.v else (atTime M T j).v)

def push (T : M.obj) (i : N M) (r : Real M) := pick M.empty (Insert T i r)

theorem pushD (u : V C F) (a : Num C I) (r : RV C x) :
    V C (fun γ => push (F γ) (I γ) (x γ)) := by
  apply V.pick (r:=fun γ => Insert (F γ) (I γ) (x γ)) (V.const _)
  apply D.all
  apply D.iff ((V.last C.up).mem (V.last C).up)
  apply D.exN
  let j := Num.norm (V.last C.up.up)
  exact (V.last C.up).up.eq (j.v.ord (V.ite (j.eq a.up.up.up) r.v.up.up.up
    (timeD u.up.up.up j).v))

theorem inserted (T : M.obj) (i : N M) (r : Real M) : Insert T i r (push T i r) := by
  let j := Num.norm (V.root M)
  obtain ⟨U,e⟩ := replace M.omega ((V.root M).ord
    (V.ite (j.eq (Num.const i)) (V.const r.v) (timeD (V.const T) j).v))
  have v : Insert T i r U := by
    intro z
    rw [e]
    constructor
    · rintro ⟨a,l,rfl⟩
      exact ⟨⟨a,l⟩,by have g := asN_v (M:=M) ⟨a,l⟩;change asN M a = _ at g;rw [g]⟩
    rintro ⟨k,rfl⟩
    exact ⟨k.v,k.ok,by rw [asN_v]⟩
  have h : push T i r = U :=
    pick_spec v fun _ b => M.ext _ _ fun z => (b z).trans (v z).symm
  exact h.symm ▸ v

theorem push_bound (T : M.obj) (i : N M) (r : Real M) : M.mem (push T i r) (Nodes M) := by
  apply (M.power_spec _ _).mpr
  intro z h
  obtain ⟨j,rfl⟩ := (inserted _ _ _ z).mp h
  apply pair_bound
  · exact (M.union_spec _ _).mpr ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),j.ok⟩
  apply (M.union_spec _ _).mpr
  refine ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),(M.power_spec _ _).mpr ?_⟩
  split
  · exact r.sub
  exact (atTime M T j).sub

theorem push_spec (T : M.obj) (i : N M) (r : Real M) (j : N M) :
    atTime M (push T i r) j = if j = i then r else atTime M T j := by
  have h : read M (push T i r) j.v = if j = i then r.v else (atTime M T j).v := by
    apply pick_spec (p:=M.atPair (push T i r) j.v)
    · exact (inserted _ _ _ _).mpr ⟨j,rfl⟩
    intro b l
    obtain ⟨k,e⟩ := (inserted _ _ _ _).mp l
    obtain ⟨d,a⟩ := op_inj e
    obtain rfl := N.ext d
    exact a
  unfold atTime
  rw [h]
  split <;> rw [view_eq]
  rfl

end CohenWords.Internal
