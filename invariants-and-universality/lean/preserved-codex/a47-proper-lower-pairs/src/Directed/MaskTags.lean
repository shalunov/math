import Directed.MaskTable
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace MaskRead
open RR.Internal.Consumer RR.Internal.Listing.Path
variable {D : Real M → Prop} {F : Real M → Real M}
variable {L : Engine M} {r : Op M}
set_option maxHeartbeats 1800000

/-- An internal cover by injectivity pieces. The same definition
includes every model label and every model piece index. -/
def Numbered (k : N M) (F : Real M → Real M) :=
  ∃ L, Requests M L ∧ AE (fun x => ∀ i, i < k → ∃ n, L i n x) ∧
    ∀ i, i < k → ∀ n x y, L i n x → L i n y →
      column (F x) i = column (F y) i → x = y

variable {L₀ : N M → N M → Real M → Prop}

def number (L₀ : N M → N M → Real M → Prop) (i : N M) (x : Real M) :=
  minim (fun n => L₀ i n x)

theorem numberD (d : Requests M L₀) (i : Num A p) (u : RV A x) :
    Num A (fun v => number L₀ (p v) (x v)) :=
  minD (P:=fun w n => L₀ (p w) n (x w)) (d i.up (Num.norm (V.last A)) u.up)

theorem number_spec (d : Requests M L₀) (h : ∃ n, L₀ i n X) :
    L₀ i (number L₀ i X) X :=
  (min_spec (P:=fun n => L₀ i n X) (fun n => d (Num.const _) n (RV.const _)) h).1

def leading (x : Real M) := tape (fun _ => bit x (cp 0 0))

def tagged (L₀ : N M → N M → Real M → Prop) (F : Real M → Real M)
    (i : N M) (x : Real M) :=
  join (leading x) (join (token (cp i (number L₀ i x))) (column (F x) i))

theorem taggedD (d : Requests M L₀) (f : Field (fun x => (F x).v)) :
    FamilyD M (tagged L₀ F) := by
  intro Γ A i x v u
  have p : RV A (fun w => leading (x w)) := by
    apply FnV.tape
    exact bitD u.up (Num.const _)
  exact p.join ((tokenD (v.cp (numberD d v u))).join (columnD (f.graph u) v))

theorem leading_bit (X : Real M) (i : N M) : bit (leading X) i = bit X (cp 0 0) := by
  rw [leading,(inside_const _).bit_tape,bit_bool]

theorem tagged_root (L₀ : N M → N M → Real M → Prop) (F : Real M → Real M)
    (i : N M) (X : Real M) :
    bit (tagged L₀ F i X) 0 = bit X (cp 0 0) := by
  have t := (join_spec (leading X)
    (join (token (cp i (number L₀ i X))) (column (F X) i)) 0).1
  rw [p0,leading_bit] at t
  exact t

theorem tagged_le (L₀ : N M → N M → Real M → Prop) (X : Real M) (i : N M) :
    TLe (tagged L₀ F i X) (column (F X) i) := by
  apply join_le
  · exact (kon _).cong fun j => (leading_bit X j).symm
  apply join_le _ (TLe.refl _)
  exact read_tape ((Check.eq ident (kon _)).congr (fun _ => (token_bit _ _).symm))

theorem untag_le (L₀ : N M → N M → Real M → Prop) (X : Real M) (i : N M) :
    TLe (column (F X) i) (tagged L₀ F i X) :=
  (join_r _ _).trans (join_r _ _)

theorem tagged_inj (q : tagged L₀ F i X = tagged L₀ F j Y) :
    i = j ∧ number L₀ i X = number L₀ j Y ∧ column (F X) i = column (F Y) j := by
  have a := congrArg sndTape q
  rw [tagged,tagged,snd_join,snd_join] at a
  have b := congrArg index (congrArg fstTape a)
  rw [fst_join,fst_join,index_token,index_token] at b
  have t := congrArg sndTape a
  rw [snd_join,snd_join] at t
  exact ⟨(cp_inj b).1,(cp_inj b).2,t⟩

theorem transfer_tags (h : Labels.Rows B k F D)
    {D₀ : Real M → Prop} (l : ∀ x, D₀ x → D x) (L₀ : N M → N M → Real M → Prop) :
    Steps D₀ (tagged L₀ F) k := by
  intro x u i b s e
  obtain ⟨j,p,q⟩ := h.transfer _ _ (l _ u) (l _ e)
    (join_congr B ((west M).equiv s x)) i b
  exact ⟨j,p,(tagged_le _ _ _).trans
    (((degree_eq _ _).mp q).2.trans (untag_le _ _ _))⟩

end MaskRead

end Directed
