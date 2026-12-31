import MartinLR.Weighted.Domination
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}
variable {e l : N M}
theorem raw_local (a : Agree X Y t) (e n : N M) : raw X e n t = raw Y e n t := by
  have u : seen (verified X e) t = seen (verified Y e) t := by
    funext i
    apply propext
    constructor
    · rintro ⟨r,l,h,g⟩
      exact ⟨r,l,(Joint.verified_local (a.mono (ll (lo_le _) (.inr l)))).mp h,g⟩
    rintro ⟨r,l,h,g⟩
    exact ⟨r,l,(Joint.verified_local (a.mono (ll (lo_le _) (.inr l)))).mpr h,g⟩
  rw [raw,raw,approx,approx,u]

theorem bank_local (a : Agree X Y t) (e n : N M) : bank X e n t = bank Y e n t := by
  apply D.ind (r:=fun s => s ≤ t → bank X e n s = bank Y e n s) _ _ _ t (refl _)
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp (((FnV.fixed (bankPC (X:=X) (kon _) (kon _) ident).1).call i).eq
      ((FnV.fixed (bankPC (X:=Y) (kon _) (kon _) ident).1).call i))
  · intro _; rw [bank_zero,bank_zero]
  intro k h l
  have u : affordable X e (S k) = affordable Y e (S k) := by
    simp only [affordable,raw_local (a.mono l)]
  rw [bank_s,bank_s,u,raw_local (a.mono l),h (le_of_lt (Sle.mp l))]

theorem uni_local (a : Agree X Y t) (n : N M) : universal X n t = universal Y n t := by
  unfold universal
  apply sigma_eq (Family.rowIn (layerDef X _) _) (Family.rowIn (layerDef Y _) _)
  intro e h
  apply bank_local
  apply a.mono
  obtain ⟨r,g⟩ := apart (Sle.mpr h)
  rw [g,cut_plus]
  exact leQ _ _

theorem rawSample (p : Computes (bit X) d) (v : Computes (bit X) a) (n : Computes (bit X) b)
    (t : Computes (bit X) c) :
    Computes (bit X) (fun i => raw (sample (d i)) (a i) (b i) (c i)) := by
  apply collectPC (F:=fun i => units (seen (verified (sample (d i)) (a i)) (c i)) (b i)) t
  apply tallyPC (T:=fun i j => seen (verified (sample (d (lo i))) (a (lo i))) (c (lo i))
    (cp (b (lo i)) (cp (hi i) j))) _ (stretchPC (kon 1) ident.right.succ)
  apply checkSome (T:=fun i r => verified (sample (d (lo (lo i)))) (a (lo (lo i)))
    (cp (b (lo (lo i))) (cp (hi (lo i)) (hi i))) r) _ (t.ap ident.left.left)
  let g := ident (o:=bit X) |>.left.left.left
  exact (Joint.table_check (p.ap g) ident.right).both
    (IU8114.Finite.rowPC ident.right (v.ap g)
      ((n.ap g).pair (ident.left.left.right.pair ident.left.right)) (kon _))

theorem affordableSample (p : Computes (bit X) d) (v : Computes (bit X) a)
    (t : Computes (bit X) b) :
    Check (bit X) (fun i => affordable (sample (d i)) (a i) (b i)) :=
  Check.le (sigmaPC (F:=fun i n => raw (sample (d i)) (a i) n (b i)) t
    (rawSample (p.ap ident.left) (v.ap ident.left) ident.right (t.ap ident.left))) (stretchPC (kon _) t)

theorem bankSample (p : Computes (bit X) d) (v : Computes (bit X) a) (n : Computes (bit X) b)
    (t : Computes (bit X) c) :
    Computes (bit X) (fun i => bank (sample (d i)) (a i) (b i) (c i)) := by
  let k := ident (o:=bit X) |>.right.left.succ
  let z := ident (o:=bit X) |>.right.right
  exact loop (s:=fun i j y => if affordable (sample (d i)) (a i) (S j) then
    (if b i < S j then raw (sample (d i)) (a i) (b i) (S j) else 0) else ev y)
    t (kon _) ((affordableSample (p.ap ident.left) (v.ap ident.left) k).choose
      ((n.ap ident.left).iflt k (rawSample (p.ap ident.left) (v.ap ident.left) (n.ap ident.left) k)
        (kon _)) (z.add z))

theorem uniSample (p : Computes (bit X) a) (n : Computes (bit X) b) (t : Computes (bit X) c) :
    Computes (bit X) (fun i => universal (sample (a i)) (b i) (c i)) :=
  sigmaPC (F:=fun i => layer (sample (a i)) (c i) (b i)) t
    (bankSample (p.ap ident.left) ident.right (n.ap ident.left)
      ((t.ap ident.left).cut ident.right.succ))

theorem joinBit (w : Computes (bit X) a) (i : Computes (bit X) b) :
    Computes (bit X) (fun j => bit (join X (sample (a j))) (b j)) := by
  let d := (compDiv _).ap i
  apply (d.right.ifz ((Computes.self (bitIn X)).ap d.left) (samplePC w d.left)).cong
  intro j
  rcases parity (b j) with ⟨k,h|h⟩
  · rw [h,div_even,hi_cp,lo_cp,ite_eq_left rfl]
    exact (join_spec _ _ _).1.symm
  rw [h,div_odd,hi_cp,lo_cp,ite_eq_right nz]
  exact (join_spec _ _ _).2.symm

theorem joinUniPC (w : Computes (bit X) a) (n : Computes (bit X) b) (t : Computes (bit X) c) :
    Computes (bit X) (fun i => universal (join X (sample (a i))) (b i) (c i)) :=
  (uniSample (Computes.tab (r:=fun i => bit (join X (sample (a i)))) t
    (joinBit (w.ap ident.left) ident.right)) n t).cong
    fun _ => (uni_local (agreeCyl (sample_mem _)) _).symm

theorem joinWindow (X : Real M) (n t : N M) :
    Window t (fun r => universal (join X r) n t) :=
  fun _ _ h => uni_local ((join_agree (x:=X) (fun _ _ => rfl) h).mono (leP _ _)) _

theorem joinUniD {Z : Γ → Real M} (X : Real M) (r : RV A Z) (u : Num A i) (v : Num A j) :
    Num A (fun z => universal (join X (Z z)) (i z) (j z)) := by
  let e := joinUniPC (X:=X) ident.left ident.right.left ident.right.right
  have b := (FnV.fixed e.1).call ((cylD r v).cp (u.cp v))
  simp only [lo_cp,hi_cp] at b
  have h : (fun z => universal (join X (sample (Cyl (Z z) (j z)))) (i z) (j z)) =
      (fun z => universal (join X (Z z)) (i z) (j z)) :=
    funext fun z => (joinWindow X _ _ _ _ (agreeCyl (sample_mem _))).symm
  rwa [h] at b
end MartinLR.Weighted
