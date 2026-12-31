import Inverse.Configuration
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

variable {D₀ G₀ H : M.obj} {s₀ : Γ → M.obj} {F : Real M → Real M → Prop}
variable {J : Real M → M.obj}

theorem bankD (s : IU823FO.V A s₀) : RV A (fun w => bankTape M (s₀ w)) := by
  apply FnV.tape
  let i := Num.norm (V.last A)
  exact (entryD s.up i.lo).bit.call i.hi

def rowCode (Q Y W : Real M) := ∃ X D₀, W = join X (bankTape M D₀) ∧ Row Q Y X D₀

theorem rowCodeD (a : RV A x) (b : RV A y) (c : RV A z) :
    D A (fun w => rowCode (x w) (y w) (z w)) := by
  apply D.exR
  apply D.ex
  let m := (RV.view (V.last A)).up
  let d := V.last A.up
  exact (Representation.eqD c.up.up (m.join (bankD d))).and (rowD a.up.up b.up.up m d)

def memberAt (W : Real M) (i : N M) :=
  tape (fun n => bit W (S (ev (cp i n))))

theorem memberAt_join (X : Real M) (D₀ : M.obj) (i : N M) :
    memberAt (join X (bankTape M D₀)) i = entry M D₀ i := by
  have q : Inside (fun i => bit (entry M D₀ (lo i)) (hi i)) := by
    let a := Num.norm (V.root M)
    exact graph_exists ((entryD (IU823FO.V.const D₀) a.lo).bit.call a.hi)
  let W := join X (bankTape M D₀)
  have p : Inside (fun n => bit W (S (ev (cp i n)))) := by
    let t := (Num.const i).cp (Num.norm (V.root M))
    exact graph_exists ((FnV.fixed (bitIn W)).call (t.add t).s)
  apply Real.by_bit
  intro n
  rw [memberAt,p.bit_tape]
  dsimp only [W,ev]
  rw [ (join_spec _ _ _).2,bit_bool]
  simp only [bankTape,q.bit_tape,lo_cp,hi_cp,bit_bool]

theorem rowCode.none (h : rowCode Q Y W) (i j : N M) :
    decoder (memberAt W i) (memberAt W j) = none := by
  obtain ⟨X,D₀,rfl,a⟩ := h
  rw [memberAt_join,memberAt_join]
  exact row_read a i j

theorem rowCode.member (h : rowCode Q Y W) (i : N M) : KCut Q Y (memberAt W i) := by
  obtain ⟨X,D₀,rfl,a⟩ := h
  rw [memberAt_join]
  exact a.2.1 i

theorem rowCode.meet (h : rowCode Q Y W) :
    ∃ m, KCut Q Y m ∧ (∀ i, degree m ≠ degree (memberAt W i)) ∧
      ∀ i j, i ≠ j → degree (memberAt W i) ≠ degree (memberAt W j) ∧
      degree (join (memberAt W i) (memberAt W j)) = degree Y ∧
      glb (memberAt W i) (memberAt W j) m := by
  obtain ⟨X,D₀,rfl,a⟩ := h
  refine ⟨X,a.1,fun i => ?_,fun i j u => ?_⟩
  · rw [memberAt_join]
    exact row_further a _
  rw [memberAt_join,memberAt_join]
  exact ⟨row_injective a u,a.2.2 i j u⟩

def rows (B X Z : Real M) (G₀ H : M.obj) :=
  ∀ i, rowCode (join B (share X Z i)) (entry M G₀ i) (entry M H i)

theorem chooseRows (ad : AD M) (w : ∀ i, configuration (join B (share X Z i)) (entry M G₀ i)) :
    ∃ H, rows B X Z G₀ H := by
  apply real_choice ad (P:=fun i => rowCode (join B (share X Z i)) (entry M G₀ i))
  · exact fun i y => rowCodeD ((RV.const B).join (shareD (RV.const X) (RV.const Z) i))
      (entryD (V.const G₀) i) y
  intro i
  obtain ⟨m,d,u⟩ := w i
  exact ⟨_,m,d,rfl,u⟩

theorem lower_pair (a : board J B P R T X Z G₀) (h : rows B X Z G₀ H)
    (e : i ≠ j) (s t : N M) :
    let C := memberAt (entry M H i) s
    let E := memberAt (entry M H j) t
    degree (join C E) = degree T ∧
      Base C (join C E) (entry M G₀ i) ∧ Base E (join C E) (entry M G₀ j) := by
  have u := (h i).member s
  have v := (h j).member t
  exact (a.2 i j e).2 _ _ ⟨u.1,u.2.1⟩ ⟨v.1,v.2.1⟩

end Inverse
