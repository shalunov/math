import RR.ModelBifield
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

variable {H : Bi M → Bi M} {B C : Bi M}

def TransformD (H : Bi M → Bi M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {C : Γ → M.obj} {x y : Γ → Real M},
    V A C → RV A x → RV A y →
      RV A (fun t => H (fromCode M (C t)) (x t) (y t))

def Mon (H : Bi M → Bi M) :=
  ∀ B C, BiD B → BiD C → Sub B C → Sub (H B) (H C)

theorem imageD (h : TransformD H) (d : BiD B) : BiD (H B) := by
  obtain ⟨c,rfl⟩ := encode_bi d
  exact fun x y => h (V.const c) x y

def Pre (H : Bi M → Bi M) (c : M.obj) := Sub (H (fromCode M c)) (fromCode M c)

theorem preD (h : TransformD H) {U : Γ → M.obj} (d : V A U) :
    D A (fun t => Pre H (U t)) := by
  apply D.allR
  apply D.allR
  apply D.allN
  let x := (RV.view (V.last A)).up.up
  let y := (RV.view (V.last A.up)).up
  let k := Num.norm (V.last A.up.up)
  exact ((bitD (h d.up.up.up x y) k).eq (Num.const _)).imp
    ((bitD (codeD d.up.up.up x y) k).eq (Num.const _))

def Forced (H : Bi M → Bi M) (x y : Real M) (k : N M) :=
  ∀ c, Pre H c → bit (fromCode M c x y) k = 1

def least (H : Bi M → Bi M) (x y : Real M) :=
  tape (fun k => if Forced H x y k then 1 else 0)

theorem forcedD (h : TransformD H) {X Y : Γ → Real M} {I : Γ → N M}
    (x : RV A X) (y : RV A Y) (i : Num A I) :
    D A (fun t => Forced H (X t) (Y t) (I t)) := by
  apply D.all
  let c := V.last A
  exact (preD h c).imp ((bitD (codeD c x.up y.up) i.up).eq (Num.const _))

theorem leastD (h : TransformD H) : BiD (least H) := by
  intro Γ A X Y u v
  exact FnV.tape (Num.cond (forcedD h u.up v.up (Num.norm (V.last _)))
    (Num.const _) (Num.const _))

theorem forced_iff (h : TransformD H) (x y : Real M) (k : N M) :
    bit (least H x y) k = 1 ↔ Forced H x y k := by
  have q : Inside (fun j => if Forced H x y j then (1 : N M) else 0) :=
    graph_exists (Num.cond (forcedD h (RV.const _) (RV.const _) (Num.norm (V.root M)))
      (Num.const _) (Num.const _))
  by_cases p : Forced H x y k <;>
    simp only [least,q.bit_tape,p,ite_true,ite_false,b1,b0,Ne.symm nz]

theorem least_sub (h : TransformD H) (d : BiD B) (p : Sub (H B) B) : Sub (least H) B := by
  obtain ⟨c,rfl⟩ := encode_bi d
  exact fun x y k t => (forced_iff h x y k).mp t c p

theorem least_fixed (h : TransformD H) (m : Mon H) : least H = H (least H) := by
  have l : BiD (least H) := leastD h
  have t : Sub (H (least H)) (least H) := by
    intro x y k a
    apply (forced_iff h x y k).mpr
    intro c p
    exact p x y k (m _ _ l (coded M c) (least_sub h (coded M c) p) x y k a)
  exact sub_anti (least_sub h (imageD h l) (m _ _ (imageD h l) l t)) t

end Lottery

end Listing
end RR.Internal
