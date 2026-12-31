import FirstJump.Minima.Internal.Random
import RR.ModelLongGrid
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K : Real M} {i j k l n m d w v : N M}


/- LR hypotheses in this lane are written literally, so importing
MartinLR.Core makes them definitionally identical to MartinLR.LR. -/
namespace Branch
open IU8114.Exit

def Alive (K : Real M) (w : N M) := ∃ r, ¬ OpenAt K 0 r ∧ InCyl r w

def Extend (K U : Real M) (i w v : N M) :=
  lo w ≤ lo v ∧ S i ≤ lo v ∧ Alive K v ∧
    ∀ r, InCyl r v → InCyl r w ∧ OpenAt U 0 (tail r i)

theorem aliveD {u : Γ → N M} (t : Num C u) (K : Real M) :
    D C (fun z => Alive K (u z)) := by
  apply D.exR
  let p := RV.view (IU823FO.V.last C)
  exact (openR K 0 p).neg.and (inCylD p t.up)

theorem extendD {u p q : Γ → N M} (K U : Real M)
    (a : Num C u) (b : Num C p) (c : Num C q) :
    D C (fun z => Extend K U (u z) (p z) (q z)) := by
  apply D.and (b.lo.le c.lo)
  apply D.and (a.s.le c.lo)
  apply D.and (aliveD c K)
  apply allR
  let t := RV.view (IU823FO.V.last C)
  exact (inCylD t c.up).imp ((inCylD t b.up).and (openR U 0 (tailD t a.up)))

def advance (K U : Real M) (i w : N M) := minim (Extend K U i w)

theorem advanceD (K U : Real M) : Step (advance K U) :=
  fun a b => minD (extendD K U a.up b.up (Num.norm (IU823FO.V.last _)))

theorem extend_exists (h : ∃ r, ¬OpenAt K 0 r ∧ InCyl r w ∧ OpenAt U 0 (tail r i)) :
    Extend K U i w (advance K U i w) := by
  apply (min_spec (P:=Extend K U i w)
    (fun u => extendD K U (Num.const _) (Num.const _) u) ?_).1
  obtain ⟨r,z,p,v,e,c⟩ := h
  let n := plus (plus (lo w) (S i)) (plus i (lo v))
  refine ⟨Cyl r n,?_⟩
  unfold Extend
  rw [Cyl,lo_tab]
  refine ⟨ll (leP _ _) (leP _ _),ll (leQ _ _) (leP _ _),⟨r,z,own _ _⟩,fun s t => ?_⟩
  have a : Agree r s n := agreeCyl t
  exact ⟨p.transfer (a.mono (ll (leP _ _) (leP _ _))),
    v,e,c.transfer (tail_agree (a.mono (leQ _ _)))⟩

/-- An internal Baire argument. The branch is an M-recursion through viable
prefixes, including at indices beyond the standard numerals. -/
theorem cylinder (z : ∃ r, ¬OpenAt K 0 r)
    (cov : ∀ r, ¬OpenAt K 0 r → ∃ i, ¬ OpenAt U 0 (tail r i)) :
    ∃ i w, Alive K w ∧ ∀ r, ¬OpenAt K 0 r → InCyl r w → ¬OpenAt U 0 (tail r i) := by
  apply Classical.byContradiction
  intro no
  have nextw (i w) (h : Alive K w) : Extend K U i w (advance K U i w) := by
    apply extend_exists
    exact Classical.byContradiction fun bad => no ⟨i,w,h,fun r a b c => bad ⟨r,a,b,c⟩⟩
  let f := iter (cp 0 0) (advance K U)
  have ins : Inside f := graph_exists (Num.iter (s:=fun _ => advance K U) (Num.const _)
    (Num.norm (IU823FO.V.root M)) (advanceD K U
      (Num.norm (IU823FO.V.last (base M))).up (Num.norm (IU823FO.V.last _))))
  have eq (i) : f (S i) = advance K U i (f i) := iter_succ _ (advanceD K U) _
  have alive (i) : Alive K (f i) := by
    apply D.ind (r:=fun j => Alive K (f j)) _ _ _ i
    · exact aliveD ((FnV.fixed ins).call (Num.norm (IU823FO.V.root M))) _
    · obtain ⟨r,h⟩ := z
      refine ⟨r,h,?_⟩
      rw [show f 0 = cp 0 0 from iter_zero _ (advanceD K U)]
      exact fun j e => (lt0 j (by rwa [lo_cp] at e)).elim
    intro j h
    rw [eq]
    exact (nextw _ _ h).2.2.1
  have step (i) : Extend K U i (f i) (f (S i)) := by rw [eq];exact nextw _ _ (alive i)
  have longer (i j) (h : i ≤ j) :
      lo (f i) ≤ lo (f j) ∧ ∀ r, InCyl r (f j) → InCyl r (f i) := by
    apply D.ind (r:=fun j => i ≤ j → lo (f i) ≤ lo (f j) ∧
        ∀ r, InCyl r (f j) → InCyl r (f i)) _ _ _ j h
    · let t := Num.norm (IU823FO.V.root M)
      let e := (FnV.fixed ins).call t
      apply D.imp ((Num.const _).le t)
      apply D.and ((Num.const _).le e.lo)
      apply allR
      let a := RV.view (IU823FO.V.last (base M))
      exact (inCylD a e.up).imp (inCylD a (Num.const _))
    · intro t
      rw [anti t (zle _)]
      exact ⟨refl _,fun _ q => q⟩
    intro k ih g
    rcases g with h|h
    · rw [h]
      exact ⟨refl _,fun _ q => q⟩
    have p := ih (ltS.mp h)
    exact ⟨ll p.1 (step k).1,fun r e => p.2 r ((step k).2.2.2 r e).1⟩
  let g := fun i => bit (sample (f (S i))) i
  let r := tape g
  have gi : Inside g := by
    let a := Num.norm (IU823FO.V.root M)
    exact graph_exists (bitD (sampleD ((FnV.fixed ins).call a.s)) a)
  have mem (j) : InCyl r (f j) := by
    intro i t
    change bit (tape g) i = _
    rw [gi.bit_tape]
    unfold g
    rw [bit_bool]
    rcases total j (S i) with e|e
    · exact (longer _ _ e).2 _ (sample_mem _) i t
    have m := (longer _ _ (.inr e)).2 _ (sample_mem _)
    exact (m.same (sample_mem _) i (tll (next _) (step i).2.1)).symm.trans (sample_mem _ i t)
  have good : ¬OpenAt K 0 r := by
    rintro ⟨w,a,b⟩
    obtain ⟨s,h,d⟩ := alive (S (lo w))
    exact h ⟨w,a,b.transfer (((mem _).same d).mono (ll (.inr (next _)) (step _).2.1))⟩
  obtain ⟨i,t⟩ := cov r good
  exact t ((step i).2.2.2 _ (mem _)).2

end Branch
end MartinLR
