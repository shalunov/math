import Inverse.Fair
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

/-- Force positive open information on the entire graph of the chosen
name in a local piece of the published 8.2.1 selector. -/
def graphName (Y : Real M) := code (bit Y)

theorem graphNameD (v : RV A y) : RV A (fun w => graphName (y w)) := by
  apply FnV.tape
  let i := Num.norm (V.last A)
  exact Num.cond ((v.up.bit.call i.lo).eq i.hi) (Num.const _) (Num.const _)

theorem graphName_bit (Y : Real M) (i j : N M) :
    bit (graphName Y) (cp i j) = 1 ↔ bit Y i = j := by
  have a : Inside (codeFn (bit Y)) := by
    let n := Num.norm (V.root M)
    exact graph_exists (Num.cond (((FnV.fixed (bitIn Y)).call n.lo).eq n.hi)
      (Num.const _) (Num.const _))
  simp only [graphName,code,a.bit_tape,codeFn,lo_cp,hi_cp]
  by_cases h : bit Y i = j <;> simp [h,Ne.symm nz]

def confirms (C X : Real M) (i t : N M) :=
  Mark C (cp i (lo t)) (hi t) ∧ InCyl X (hi t)

theorem confirmsPC (u : TLe C T) (v : TLe X T) (r : Computes (bit T) a) (s : Computes (bit T) b) :
    Check (bit T) (fun j => confirms C X (a j) (b j)) := by
  have q := Check.eq (Computes.ap u ((r.pair s.left).pair s.right)) (kon 1)
  apply (q.congr (Q:=fun i => Mark C (cp (a i) (lo (b i))) (hi (b i))) (fun _ => bit_one)).both
  exact checkEvery (T:=fun i j => bit X j = IU823FO.bool (look (hi (b i)) j))
    (Check.eq (Computes.ap v ident.right)
      ((s.right.ap ident.left).look ident.right).bool) s.right.left

theorem readGraph (a : TLe C T) (b : TLe X T)
    (h : ∀ i, bit (graphName Y) i = 1 ↔ OpenAt C i X) : TLe Y T := by
  have t (i : N M) : Machine.Smallest (confirms C X i) (minim (confirms C X i)) := by
    apply min_spec (confirmsPC a b (kon i) ident).localPred
    obtain ⟨w,p,q⟩ := (h _).mp ((graphName_bit Y i (bit Y i)).mpr rfl)
    exact ⟨cp (bit Y i) w,by simp only [confirms,lo_cp,hi_cp]; exact ⟨p,q⟩⟩
  have v : Computes (bit T) (fun n => minim (confirms C X n)) := by
    have p := confirmsPC a b ident.left ident.right
    unfold Check at p
    apply Computes.search p
    intro i
    simp only [lo_cp,hi_cp,Ne,zero_test]
    exact t i
  exact v.left.cong fun i => ((graphName_bit Y i _).mp ((h _).mpr
    ⟨_,(t i).1⟩)).symm

def bankTape (M : Model.{u}) (H : M.obj) :=
  tape (fun i => bit (IU821FO.entry M H (lo i)) (hi i))

theorem bank_le (H : M.obj) (n : N M) : TLe (IU821FO.entry M H n) (bankTape M H) := by
  have q : Inside (fun i => bit (IU821FO.entry M H (lo i)) (hi i)) := by
    let a := Num.norm (V.root M)
    exact graph_exists ((entryD (IU823FO.V.const H) a.lo).bit.call a.hi)
  apply ((Computes.self (bitIn (bankTape M H))).ap ((kon n).pair ident)).cong
  intro i
  simp only [bankTape,q.bit_tape,lo_cp,hi_cp,bit_bool]

end Inverse
