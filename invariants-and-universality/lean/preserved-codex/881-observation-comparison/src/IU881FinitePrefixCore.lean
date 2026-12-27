import IU881AllFlipCore
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding

def sameAfter (k : N M) (x y : Real M) := ∀ i, k ≤ i → bit x i = bit y i

theorem sameAfterD {z : Γ → Real M} (u : Num A i) (s : RV A y) (t : RV A z) :
    D A (fun a => sameAfter (i a) (y a) (z a)) := by
  apply D.allN
  have k := Num.norm (V.last A)
  exact (u.up.le k).imp ((s.up.bit.call k).eq (t.up.bit.call k))

theorem same_step (k : N M) (x y : Real M) :
    sameAfter (S k) x y ↔ sameAfter k x y ∨ sameAfter k (orbitFlip k x) y := by
  constructor
  · intro h
    by_cases a : bit x k = bit y k
    · left
      rintro i (e|v)
      · exact e ▸ a
      exact h i (Sle.mpr v)
    right
    intro i v
    rw [orbitFlip_bit]
    rcases v with rfl|v
    · rcases two_bits x k with r|r <;> rcases two_bits y k with s|s <;> simp_all [nz,Ne.symm nz]
    rw [ite_eq_right (ne_of_lt v).symm,h i (Sle.mpr v)]
  intro a i v
  have e := Sle.mp v
  rcases a with a|a
  · exact a _ (.inr e)
  have b := a i (.inr e)
  rwa [orbitFlip_bit,ite_eq_right (ne_of_lt e).symm] at b

def allPrefixes (E : M.obj) (k : N M) (x : Real M) :=
  ∀ y : Real M, sameAfter k x y → M.mem y.v E

theorem prefixes_code (E : M.obj) : tapeSequence M (allPrefixes E) := by
  intro Γ A i y u v
  apply D.allR
  have t := RV.view (V.last A)
  exact (sameAfterD u.up v.up t).imp (t.v.mem (V.const E))

def prefixCore (E : M.obj) (k : N M) := tapeSet M (allPrefixes E k)

theorem prefixCoreV (E : M.obj) (u : Num A i) :
    V A (fun a => prefixCore E (i a)) :=
  vcut (V.const _) (prefixes_code E u.up (RV.view (V.last _)))

theorem prefix_core_mem (E : M.obj) (k : N M) (x : Real M) :
    M.mem x.v (prefixCore E k) ↔ allPrefixes E k x :=
  tapeSet_real (fun v => prefixes_code E (Num.const k) v) x

theorem prefix_core_zero (v : M.mem E (ActualBorel M)) : prefixCore E 0 = E := by
  apply event_congr (fun w => prefixes_code E (Num.const 0) w) v
  intro x
  refine ⟨fun h => h x (fun _ _ => rfl),fun h y s => ?_⟩
  have g : x = y := Real.by_bit (fun i => s i (zle _))
  exact g ▸ h

theorem prefix_core_step (k : N M) (v : M.mem (prefixCore E k) (ActualBorel M)) :
    prefixCore E (S k) = TapeMeet M (prefixCore E k) (flipPull k (prefixCore E k)) := by
  apply event_congr (fun w => prefixes_code E (Num.const (S k)) w) (borel_meet v (flip_borel k v))
  intro x
  rw [tapeMeet_spec,flip_mem,prefix_core_mem,prefix_core_mem]
  exact ⟨fun h => ⟨fun y u => h y ((same_step _ _ _).mpr (.inl u)),
    fun y u => h y ((same_step _ _ _).mpr (.inr u))⟩,
    fun h y u => ((same_step _ _ _).mp u).elim (h.1 y) (h.2 y)⟩

theorem prefix_core_full (m : NativeFair M μ) (v : fullEvent M μ E) (k : N M) :
    fullEvent M μ (prefixCore E k) := by
  apply D.ind (r:=fun i => fullEvent M μ (prefixCore E i)) _ _ _ k
  · have w := prefixCoreV E (Num.norm (V.root M))
    exact (w.mem (V.const _)).and (((V.const μ).rd w).eq (V.const _))
  · rw [prefix_core_zero v.1]; exact v
  intro i h
  rw [prefix_core_step i h.1]
  exact full_meet_event m h ⟨flip_borel _ h.1,(flip_mass m i h.1).trans h.2⟩

def prefixClosed (E : M.obj) :=
  ClopenDiff M (IU882.C M) (tapeSet M (fun x => ∃ k, ¬ allPrefixes E k x))

theorem prefix_closed_full (m : NativeFair M μ) (v : fullEvent M μ E) :
    fullEvent M μ (prefixClosed E) := by
  apply full_not_zero m
  apply null_ex (F:=fun k x => ¬ allPrefixes E k x) m (fun i w => (prefixes_code E i w).neg)
  intro k
  have s := prefix_core_full m v k
  have c : BTest M (allPrefixes E k) := ⟨fun w => prefixes_code E (Num.const k) w,s.1⟩
  exact avoids_full m c.neg s (fun x a g => g ((prefix_core_mem E k x).mp a))

theorem prefix_closed_mem (x : Real M) :
    M.mem x.v (prefixClosed E) ↔ ∀ k, allPrefixes E k x := by
  have c : tapeSequence M (fun k x => ¬ allPrefixes E k x) := fun i w => (prefixes_code E i w).neg
  rw [prefixClosed,clopenDiff_spec,tapeSet_real (tape_ex (F:=fun k x => ¬ allPrefixes E k x) c),
    and_iff_right (show M.mem x.v (IU882.C M) from (M.power_spec _ _).mpr x.sub)]
  simp only [not_exists,not_not]

end IU881.Freeze
