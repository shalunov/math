import Inverse.Solve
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

def lag (Z : Real M) (i n : N M) := if n < i then 0 else bit Z (IU823FO.cut n i)
def delay (Z : Real M) (i : N M) := tape (lag Z i)
def share (P Z : Real M) (i : N M) := toggle P (delay Z i)

theorem lagD (u : RV A z) (v : Num A p) (l : Num A q) :
    Num A (fun w => lag (z w) (p w) (q w)) :=
  Num.cond (l.lt v) (Num.const _) (u.bit.call (l.cut v))

theorem delayD (u : RV A z) (v : Num A p) : RV A (fun w => delay (z w) (p w)) :=
  FnV.tape (t:=fun w => lag (z w) (p w)) (lagD u.up v.up (Num.norm (V.last A)))
theorem shareD (u : RV A x) (v : RV A z) (l : Num A p) :
    RV A (fun w => share (x w) (z w) (p w)) := toggleD u (delayD v l)

theorem delay_bit (Z : Real M) (i n : N M) : bit (delay Z i) n = lag Z i n := by
  have p : Inside (lag Z i) :=
    graph_exists (lagD (RV.const Z) (Num.const i) (Num.norm (V.root M)))
  rw [delay,p.bit_tape,lag]
  split <;> simp

theorem delay_le (u : TLe Z X) (i : N M) : TLe (delay Z i) X :=
  (ident.iflt (kon i) (kon 0) (Computes.ap u (ident.cut (kon i)))).cong
    fun j => (delay_bit Z i j).symm

theorem share_le (u : TLe P X) (v : TLe Z X) (i : N M) : TLe (share P Z i) X :=
  toggle_le u (delay_le v i)

theorem earlier (g : i < j) (p : j ≤ plus i n) :
    IU823FO.cut (plus i n) j < n := by
  obtain ⟨d,e⟩ := apart p
  rw [e,cut_plus]
  apply (total n d).resolve_left
  intro l
  have h := llt (monoR i l) (show plus i d < plus j d from by
    rw [comm i d,comm j d]
    exact strictR d g)
  exact nlt (.inl e.symm) h

theorem extract_bit (P Z : Real M) (i j n : N M) :
    bx (bx (bit (share P Z i) (plus i n)) (bit (share P Z j) (plus i n)))
      (lag Z j (plus i n)) = bit Z n := by
  have d : lag Z i (plus i n) = bit Z n := by rw [lag,ite_eq_right (nlt (leP _ _)),cut_plus]
  rw [share,share,toggle_bit,toggle_bit,delay_bit,delay_bit,d]
  generalize bit P (plus i n) = a
  generalize lag Z j (plus i n) = b
  have k := bxc a (bit Z n)
  rw [k]
  by_cases g : a = 0 <;> by_cases v : b = 0 <;> by_cases w : bit Z n = 0 <;>
    simp [IU823FO.bx,g,v,w,IU823FO.bool,nz] <;> simpa only [IU823FO.bool,ite_eq_right w] using bit_bool Z n

/-- Two distinct shifted shares recover all of Z in the true internal
Turing order. The earlier bits of Z needed at digit n are already in
the prefix formed by the triangular computation. -/
theorem reveal (g : i < j) (u : TLe (share P Z i) X) (v : TLe (share P Z j) X) :
    TLe Z X := by
  let r := (kon (o:=bit X) i).add ident.left
  let d := (Computes.ap u r).bx (Computes.ap v r)
  let c := r.iflt (kon j) (kon 0) (ident.right.look (r.cut (kon j)))
  apply solve (bitIn Z) (d.bx c)
  intro n
  simp only [lo_cp,hi_cp]
  rw [←extract_bit P Z i j n]
  apply congrArg
  unfold lag
  split
  · rfl
  rename_i l
  exact (look_tab (bitIn Z) (earlier g ((total _ _).resolve_right l))).symm

theorem rejoin (h : i ≠ j) (u : TLe (share P Z i) X) (v : TLe (share P Z j) X) :
    TLe (join P Z) X := by
  have q : TLe Z X := by
    rcases total i j with b|b
    · exact reveal (b.resolve_left h) u v
    exact reveal b v u
  exact join_le ((toggle_cancel P (delay Z i)) ▸ toggle_le u (delay_le q i)) q

theorem share_join (P Z : Real M) (h : i ≠ j) :
    degree (join (share P Z i) (share P Z j)) = degree (join P Z) := by
  apply (degree_eq _ _).mpr
  exact ⟨join_le (share_le (join_l _ _) (join_r _ _) _)
    (share_le (join_l _ _) (join_r _ _) _), rejoin h (join_l _ _) (join_r _ _)⟩

end Inverse
