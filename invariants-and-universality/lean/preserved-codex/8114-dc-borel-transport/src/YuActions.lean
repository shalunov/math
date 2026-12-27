import YuWalk

open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8114.Transport
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M} {B : Basis C}
variable {P Q : M.obj → Prop} {x y : M.obj → Real M}
variable {i j : Γ → N M} {a : Γ → M.obj}

variable {F : N M → Real M → Real M} {r s : Γ → Real M} {t n : N M} {u v : Real M}

variable {f g : Real M → Real M}
theorem RealMap.thenMap (dc : DC M) (h : RealMap f) (b : RealMap g) :
    RealMap (fun x => g (f x)) :=
  ⟨real_graph fun x => b.apply (h.apply x),
    fun i => whole (P:=fun x => bit (g (f x)) i = 1)
      ((((input dc).comp dc h).comp dc b).coord i)⟩

theorem act_map (dc : DC M) (d : Fields F) (b : ∀ i, RealMap (F i)) (t n : N M) :
    RealMap (act F t n) := by
  let P := fun j => ∃ z, ∀ x, unpack z x = act F t j x
  have e (j) : P j ↔ RealMap (act F t j) := by
    constructor
    · rintro ⟨z,h⟩
      rw [← funext h]
      exact unpack_map dc z
    intro a
    obtain ⟨z,h⟩ := represents_map dc a
    exact ⟨z,fun x => congrFun h x⟩
  apply (e n).mp
  apply D.ind (r:=P) _ _ _ n
  · apply D.exR
    apply D.allR
    let x := RV.view (V.last (base M).up)
    exact equalD (unpackD (RV.view (V.last (base M))).up x)
      (actD d (Num.const _) (Num.norm (V.root M)).up.up x)
  · apply (e 0).mpr
    rw [show act F t 0 = fun x => x from funext (act_zero d t)]
    exact ⟨real_graph fun x => x,fun i => whole (P:=fun x => bit x i = 1) ((input dc).coord i)⟩
  intro i ih
  apply (e _).mpr
  rw [show act F t (S i) = fun x => F (letter t i) (act F t i x) from funext (act_succ d t i)]
  exact ((e _).mp ih).thenMap dc (b _)

def atWord (F : N M → Real M → Real M) (w : N M) := act F (hi w) (lo w)
def array (F : N M → Real M → Real M) (T : Real M → Real M) (x : Real M) :=
  tape (fun i => bit (T (atWord F (lo i) x)) (hi i))

theorem array_bit (d : Fields F) (b : RealMap f) (x : Real M) (i : N M) :
    bit (array F f x) i = bit (f (atWord F (lo i) x)) (hi i) := by
  let m := Num.norm (V.root M)
  have h : Inside (fun i => bit (f (atWord F (lo i) x)) (hi i)) :=
    graph_exists (bitD (b.apply (actD d m.lo.hi m.lo.lo (RV.const x))) m.hi)
  exact (h.bit_tape i).trans (bit_bool _ _)

theorem array_map (dc : DC M) (d : Fields F) (a : ∀ i, RealMap (F i)) (b : RealMap f) :
    RealMap (array F f) := by
  refine ⟨real_graph ?_,fun i => ?_⟩
  · intro Γ A r v
    let m := Num.norm (V.last A)
    apply FnV.tape
    exact bitD (b.apply (actD d m.lo.hi m.lo.lo v.up)) m.hi
  exact coded_congr _ (((act_map dc d a (hi (lo i)) (lo (lo i))).thenMap dc b).2 (hi i))
    fun x => by rw [array_bit d b]; rfl

open Computes
theorem identity_row (d : Fields F) (b : RealMap f) (x : Real M) :
    TLe (f x) (array F f x) := by
  apply ((Computes.self (bitIn (array F f x))).ap ((kon (cp 0 0)).pair ident)).cong
  intro n
  rw [array_bit d b,lo_cp,hi_cp,atWord,lo_cp,hi_cp,act_zero d]

def prepend (i w : N M) := cp (S (lo w)) (cp i (hi w))
theorem reads_prepend (d : Fields F) (i w : N M) (x : Real M) :
    atWord F (prepend i w) x = atWord F w (F i x) := by
  rw [atWord,prepend,lo_cp,hi_cp,act_prepend d]; rfl

theorem reindex (d : Fields F) (b : RealMap f) (x : Real M) (i : N M) :
    TLe (array F f (F i x)) (array F f x) := by
  have q : Computes (bit (array F f x)) (fun j => cp (prepend i (lo j)) (hi j)) :=
    (ident.left.left.succ.pair ((kon i).pair ident.left.right)).pair ident.right
  apply ((Computes.self (bitIn _)).ap q).cong
  intro j
  rw [array_bit d b,array_bit d b,lo_cp,hi_cp,reads_prepend d]

end IU8114.Transport
