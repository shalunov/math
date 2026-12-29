import RR.ModelGapNative
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

namespace Trial
variable {A' : Moves M} {G : Real M → Prop} {H R : M.obj}
variable {X : Γ → Real M} {I : Γ → N M} {F : Γ → M.obj}

def chargeAt (M : Model.{u}) (H : M.obj) (x : Real M) :=
  asN M (read M H x.v)
theorem chargeD (h : V A F) (x : RV A X) :
    Num A (fun z => chargeAt M (F z) (X z)) := Num.norm (h.rd x.v)

def Scalar (f : Real M → N M) := ∀ {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M},
  RV A x → Num A (fun z => f (x z))

theorem scalar_code {f : Real M → N M} (u : Scalar f) : ∃ h, chargeAt M h = f := by
  let Q := fun z => ∃ x : Real M, z = M.ordered x.v (f x).v
  have t : D (base M) Q := by
    apply D.exR
    let a := RV.view (V.last (base M))
    exact (V.root M).up.eq (a.v.ord (u a).v)
  let Y := M.sUnion (M.pair (M.power M.omega) M.omega)
  obtain ⟨C,e⟩ := sep (M.power (M.power Y)) t
  refine ⟨C,?_⟩
  funext x
  have p : M.mem x.v Y := (M.union_spec _ _).mpr
    ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),(M.power_spec _ _).mpr x.sub⟩
  have q : M.mem (f x).v Y := (M.union_spec _ _).mpr
    ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),(f x).ok⟩
  have h : read M C x.v = (f x).v := by
    apply pick_spec (p:=M.atPair C x.v)
    · exact (e _).mpr ⟨pair_bound p q,x,rfl⟩
    intro y v
    obtain ⟨a,l⟩ := ((e _).mp v).2
    obtain ⟨g,h⟩ := op_inj (M:=M) l
    rwa [Real.ext g]
  rw [chargeAt,h,asN_v]

def flow (A' : Moves M) (G : Real M → Prop) (f : Real M → N M) (x : Real M) :=
  if G x then 0 else sigma (eight A'.m) (fun i => f (A'.T i x))

def seed (G : Real M → Prop) (x : Real M) : N M := if G x then 0 else 1
theorem seedD (g : Region M G) : Scalar (seed G) :=
  fun x => Num.cond (g x) (Num.const _) (Num.const _)

theorem flowD (a : Moves M) (g : Region M G) (h : V A F) (x : RV A X) :
    Num A (fun z => flow a G (chargeAt M (F z)) (X z)) :=
  Num.cond (g x) (Num.const _) (sigmaD (F:=fun z i => chargeAt M (F z) (a.T i (X z)))
    (Num.const _) (chargeD h.up (a.stepD (Num.norm (V.last A)) x.up)))

def ledger (M : Model.{u}) (H : M.obj) (n : N M) := chargeAt M (read M H n.v)
theorem atD (v : V A F) (i : Num A I) (x : RV A X) :
    Num A (fun z => ledger M (F z) (I z) (X z)) := chargeD (v.rd i.v) x

def Tracked (a : Moves M) (G : Real M → Prop) (n : N M) (H : M.obj) :=
  (∀ x, ledger M H 0 x = seed G x) ∧
  ∀ i, i < n → ∀ x, ledger M H (S i) x = flow a G (ledger M H i) x

theorem trackedD (a : Moves M) (g : Region M G) (n : Num A I) (v : V A F) :
    D A (fun z => Tracked a G (I z) (F z)) := by
  apply D.and
  · apply allR
    let x := RV.view (V.last A)
    exact (atD v.up (Num.const _) x).eq (seedD g x)
  apply D.allN
  let i := Num.norm (V.last A)
  apply D.imp (i.lt n.up)
  apply allR
  let y := RV.view (V.last A.up)
  exact (atD v.up.up i.s.up y).eq (flowD a g (v.up.up.rd i.up.v) y)

theorem Tracked.restrict (u : Tracked A' G n H) (r : m ≤ n) :
    Tracked A' G m H := ⟨u.1,fun _ e => u.2 _ (tll e r)⟩

theorem Tracked.extend (g : Region M G) (u : Tracked A' G n H) :
    ∃ R, Tracked A' G (S n) R := by
  obtain ⟨B,p⟩ := scalar_code (f:=flow A' G (ledger M H n)) (fun x => flowD A' g (V.const _) x)
  let z := Num.norm (V.root M)
  obtain ⟨R,r⟩ := seq_exists M (f:=fun i => if i = S n then B else read M H i.v)
    (V.ite (z.eq (Num.const _)) (V.const _) ((V.const _).rd z.v))
  have e (j : N M) (l : j ≤ n) : ledger M R j = ledger M H j := by
    rw [ledger,r,ite_eq_right (ne_of_lt (ltS.mpr l)),ledger]
  refine ⟨R,fun x => (congrFun (e _ (zle _)) x).trans (u.1 x),?_⟩
  intro i l x
  rw [e _ (ltS.mp l)]
  rcases ltS.mp l with rfl|v
  · rw [ledger,r,ite_eq_left rfl,p]
  rw [e _ (Sle.mpr v)]
  exact u.2 _ v _

end Trial

end Shift
end Lottery
end Listing
end RR.Internal
