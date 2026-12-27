import S852Graph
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

theorem testEven (μ : M.obj) (r : Real M) (n k : N M) :
    Test M μ r (S n) (ev k) ↔ Test M μ r n k := by
  unfold Test; rw [end_even]

theorem odd_case (p : BorelProb M μ) (r : Real M) (n k : N M)
    (ih : ∀ j, num (output M μ r) n < j ↔ Test M μ r n j) :
    num (output M μ r) (S n) < S (ev k) ↔ Test M μ r (S n) (S (ev k)) := by
  let t := output M μ r
  rcases total (num t n) k with (e|l)|l
  · rw [numS,output_bit,bits,←trajectory,show num (output M μ r) n = k from e,digit]
    split
    next h => rw [p0]; exact iff_of_true (next _) h
    next h =>
      rw [show (1:N M) = S 0 from rfl,ps,p0]
      exact iff_of_false (ir _) h
  · exact iff_of_true (trans ((less_even _ _ _).mpr l) (next _))
      (nested p r (le_of_lt (next _)) ((testEven _ _ _ _).mpr ((ih _).mp l)))
  · have u : ¬Test M μ r (S n) (S (ev k)) := by
      intro v
      have d : S (ev k) ≤ ev (S k) := by rw [evS]; exact le_of_lt (next _)
      exact nlt (Sle.mpr l) ((ih (S k)).mpr ((testEven _ _ _ _).mp (nested p r d v)))
    exact iff_of_false (nlt (ll (le_of_lt (evlt l)) (bounds _ _).1)) u

theorem intervals (p : BorelProb M μ) (r : Real M) (n : N M) :
    ∀ k, num (output M μ r) n < k ↔ Test M μ r n k := by
  apply D.ind (r:=fun n => ∀ k, num (output M μ r) n < k ↔ Test M μ r n k) _ _ _ n
  · apply D.allN
    let n := (Num.norm (V.root M)).up
    let k := Num.norm (V.last (base M))
    exact ((numD (RV.const _) n).lt k).iff (cutD (endD _ n k) (RV.const _))
  · intro k; rw [num0]
    rcases zle k with h|h
    · rw [←h]
      apply iff_of_false (lt0 _)
      unfold Test cut; rw [end_zero p]
      exact fun t => t.elim (Ne.symm (IU851.one_ne_zero _))
        (fun ⟨_,s⟩ => IU851.lower_zero _ _ s)
    exact iff_of_true h (.inl (end_top p (by rw [pow0]; exact Sle.mpr h)))
  intro j ih k
  obtain ⟨i,e⟩ := parity k
  rcases e with rfl|rfl
  · rw [less_even,testEven]; exact ih _
  exact odd_case p r j i ih

theorem atom_interval (p : BorelProb M μ) (a r : Real M) (n : N M) :
    Cyl (output M μ r) n = Cyl a n ↔
      Test M μ r n (S (num a n)) ∧ ¬Test M μ r n (num a n) := by
  rw [←num_cyl,←intervals p,←intervals p,ltS]
  exact ⟨fun e => ⟨.inl e,fun h => ne_of_lt h e⟩,fun h => h.1.resolve_right h.2⟩

variable {s : M.obj}
theorem segment_pre (p : BorelProb M μ) (t : Realizes M μ s) (n k : N M) :
    IU851.pre M s (event (segment n k)) = event (cut M (endpoint M μ n k)) := by
  apply M.ext; intro z
  rw [mem_pre,mem_event (cutR _ _)]
  apply and_congr_right; intro v
  let a : Real M := ⟨z,(M.power_spec _ _).mp v⟩
  change M.mem (read M s a.v) _ ↔ cut M _ (view M a.v)
  rw [t.2 a,mem_real (segR _ _),view_eq]
  exact intervals p a n k

theorem atom_diff (a : Real M) (n : N M) :
    event (atom n (Cyl a n)) = IU851.compl M
      (event (segment n (S (num a n)))) (event (segment n (num a n))) := by
  apply M.ext; intro z
  rw [mem_event (atomR _ _),mem_compl,mem_event (segR _ _),mem_event (segR _ _)]
  unfold atom segment
  rw [←num_cyl,ltS]
  exact ⟨fun h => ⟨⟨h.1,.inl h.2⟩,fun u => ne_of_lt u.2 h.2⟩,
    fun h => ⟨h.1.1,h.1.2.resolve_right (fun v => h.2 ⟨h.1.1,v⟩)⟩⟩
end IU852FO.Sampler
