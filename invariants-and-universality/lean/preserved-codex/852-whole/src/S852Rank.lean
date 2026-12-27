import S852Cuts
open IU16410 IU823FO IU821FO IU852FO Classical
open IU851 (UnitValue Adds BorelProb Fair C mem_cup mem_compl mem_meet mem_pre)
noncomputable section
namespace IU852FO.Sampler
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3900
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M} {i j : Γ → N M} {f g : Γ → M.obj}
local infixl:70 " ⊗ " => prod
local infixl:65 " ⊞ " => plus
variable {X Y Z T μ coin : M.obj} {a b c d e n m k : N M}

def num (r : Real M) := iter 0 (fun i v => ev v ⊞ bit r i)
theorem numD (r : RV A x) (u : Num A i) :
    Num A (fun t => num (x t) (i t)) := by
  unfold num ev; apply Num.iter (Num.const _) u
  let v := Num.norm (V.last A.up)
  exact (v.add v).add (bitD r.up.up (Num.norm (V.last A)).up)
theorem stNum (r : Real M) : Step (fun i v => ev v ⊞ bit r i) :=
  fun u v => (v.add v).add (bitD (RV.const r) u)
@[simp] theorem num0 (r : Real M) : num r 0 = 0 := iter_zero _ (stNum r)
theorem numS (r : Real M) (n : N M) : num r (S n) = ev (num r n) ⊞ bit r n :=
  iter_succ _ (stNum r) _
theorem powS (n : N M) : pow (S n) = ev (pow n) := stretch_s _ _
theorem pow0 : pow (0 : N M) = 1 := stretch_zero _
theorem bounds (r : Real M) (n : N M) :
    ev (num r n) ≤ num r (S n) ∧ num r (S n) ≤ S (ev (num r n)) := by
  rw [numS]; refine ⟨leP _ _,?_⟩
  unfold bit; split
  · rw [show (1:N M) = S 0 from rfl,ps,p0]; exact refl _
  rw [p0]; exact le_of_lt (next _)

theorem ev_mono (l : a ≤ b) : ev a ≤ ev b := sum_mono l l
theorem less_even (r : Real M) (n k : N M) :
    num r (S n) < ev k ↔ num r n < k :=
  ⟨fun l => (split_lt _ _).resolve_right fun h =>
    nlt (ll (ev_mono h) (bounds r n).1) l,
    fun l => llt (bounds r n).2 (evlt l)⟩

theorem num_lt (r : Real M) (n : N M) : num r n < pow n := by
  apply D.ind (r:=fun n => num r n < pow n) _ _ _ n
  · let j := Num.norm (V.root M)
    exact (numD (RV.const _) j).lt (stretchD (Num.const _) j)
  · rw [num0,pow0]; exact next _
  · intro j h; rwa [powS,less_even]

theorem num_eq {r t : Real M} (n : N M) : num r n = num t n ↔ Agree r t n := by
  apply D.ind (r:=fun n => num r n = num t n ↔ Agree r t n) _ _ _ n
  · let i := Num.norm (V.root M)
    exact ((numD (RV.const _) i).eq (numD (RV.const _) i)).iff
      (agreeD (RV.const _) (RV.const _) i)
  · exact ⟨fun _ i l => (lt0 i l).elim,fun _ => (num0 r).trans (num0 t).symm⟩
  intro j p
  constructor
  · intro e
    have u : num r j = num t j := anti
      ((total _ _).resolve_right (fun q => nlt (bounds r j).1 (e.symm ▸ (less_even t _ _).mpr q)))
      ((total _ _).resolve_right (fun q => nlt (bounds t j).1 (e ▸ (less_even r _ _).mpr q)))
    rw [numS,numS,u] at e
    intro i l
    rcases ltS.mp l with rfl|d
    · exact cancel e
    exact p.mp u _ d
  · intro v
    rw [numS,numS,p.mpr (v.mono (le_of_lt (next _))),v j (next _)]

theorem num_cyl (r t : Real M) (n : N M) :
    num r n = num t n ↔ Cyl r n = Cyl t n := by
  rw [num_eq]
  exact ⟨cyl_eq,fun h => agreeCyl (by rw [h]; exact own _ _)⟩

theorem num_child (r : Real M) (n : N M) (b : N M) (v : b = 0 ∨ b = 1) :
    ∃ t, num t (S n) = ev (num r n) ⊞ b := by
  obtain ⟨t,p⟩ := child (n:=n) (w:=Cyl r n) ⟨r,rfl⟩ v
  rw [cyl_extend] at p
  obtain ⟨h,e⟩ := extend_inj (n:=n) ⟨r,rfl⟩ ⟨t,rfl⟩ p
  exact ⟨t,by rw [numS,(num_cyl r t n).mpr h,e]⟩

theorem num_onto (n : N M) : ∀ k, k < pow n → ∃ r : Real M, num r n = k := by
  apply D.ind (r:=fun n => ∀ k, k < pow n → ∃ r : Real M, num r n = k) _ _ _ n
  · apply D.allN
    let i := (Num.norm (V.root M)).up
    let k := Num.norm (V.last (base M))
    apply D.imp (k.lt (stretchD (Num.const _) i))
    apply D.exR
    exact (numD (RV.view (V.last _)) i.up).eq k.up
  · intro k h
    rw [pow0] at h
    exact ⟨view M M.empty,(num0 _).trans (anti (zle _) (ltS.mp h))⟩
  intro j ih k h
  rw [powS] at h
  obtain ⟨b,p⟩ := parity k
  have e : ev b ≤ k := p.elim (fun t => .inl t.symm) (fun t => .inr (t ▸ next _))
  obtain ⟨r,rfl⟩ := ih b ((split_lt _ _).resolve_right fun t => nlt (ev_mono t) (llt e h))
  rcases p with rfl|rfl
  · simpa only [p0] using num_child r j 0 (.inl rfl)
  simpa only [show (1:N M) = S 0 from rfl,ps,p0] using num_child r j 1 (.inr rfl)

def segment (n k : N M) (r : Real M) := num r n < k
theorem segR (n k : N M) : Region M (segment n k) :=
  fun t => (numD t (Num.const _)).lt (Num.const _)
theorem segL (n k : N M) : Local n (segment n k) :=
  fun r _ e h => by unfold segment at *; rwa [←(num_eq _).mpr e]
theorem segB (n k : N M) : BSet (segment n k) := local_measurable (segR _ _) (segL n k)

theorem seg_count (n k : N M) : k ≤ pow n → size (segment n k) n = k := by
  apply D.ind (r:=fun k => k ≤ pow n → size (segment n k) n = k) _ _ _ k
  · let u := Num.norm (V.root M)
    apply D.imp (u.le (Num.const _))
    apply Num.eq _ u
    apply countD (P:=fun z => slice (segment n (asN M z)) n)
    apply D.exR
    let x := RV.view (V.last (base M).up)
    let j := Num.norm (V.last (base M))
    exact (j.up.eq (cylD x (Num.const _))).and ((numD x (Num.const _)).lt u.up.up)
  · exact fun _ => Card.value (Card.zero (fun _ ⟨_,_,v⟩ => lt0 _ v))
  · intro i ih l
    obtain ⟨x,t⟩ := num_onto n i (Sle.mp l)
    have s := size_card (segR n i) n
    rw [ih (le_of_lt (Sle.mp l))] at s
    apply Card.value
    apply s.insert (x:=Cyl x n)
    · intro p
      have q : num x n < i := from_slice (segL n i) p
      exact ir _ (t ▸ q)
    intro w
    constructor
    · rintro ⟨r,rfl,p⟩
      rcases ltS.mp p with e|e
      · exact .inr ((num_cyl r x n).mp (e.trans t.symm))
      exact .inl ⟨r,rfl,e⟩
    · rintro (⟨r,rfl,p⟩|rfl)
      · exact ⟨r,rfl,ltS.mpr (.inr p)⟩
      exact ⟨x,rfl,ltS.mpr (.inl t)⟩
end IU852FO.Sampler
