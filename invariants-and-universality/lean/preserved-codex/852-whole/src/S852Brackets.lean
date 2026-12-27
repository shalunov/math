import S852Rank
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


theorem pNZ (n : N M) : pow n ≠ 0 := Ne.symm (ne_of_lt (pow_pos n))

theorem scale {r : N M} (v : Upper M X a b) (p : 0 < r) :
    Upper M X (a ⊗ r) (b ⊗ r) := by
  intro i j t e; rw [←mulA,mulSwap a]
  exact mulLt (v _ _ t e) p

theorem top_bound (h : Upper M M.one k d) (v : d ≠ 0) : d ≤ k :=
  (total _ _).resolve_right fun l => ir _ (h k d v (.inl ⟨rfl,l⟩))

theorem seg_upper (law : Fair M coin) (l : k ≤ pow n) :
    Upper M (read M coin (event (segment n k))) k (pow n) := by
  have t := local_upper law (segR n k) (segL _ _)
  rwa [seg_count n k l] at t

theorem seg_lower (law : Fair M coin) (l : k ≤ pow n) (b0 : b ≠ 0)
    (h : a ⊗ pow n < k ⊗ b) : IU851.Below M (read M coin (event (segment n k))) a b := by
  let P := segment n k
  let Q := fun x => ¬P x
  let U := fun x : Real M => (0:N M) = 0
  have p : Region M P := segR _ _
  have q : Region M Q := fun t => (p t).neg
  have u : Region M U := fun _ => (Num.const _).eq (Num.const _)
  have s : size U n = pow n := by
    have e : slice U n = Level n := funext fun _ =>
      propext ⟨fun ⟨r,v,_⟩ => ⟨r,v⟩,fun ⟨r,v⟩ => ⟨r,v,rfl⟩⟩
    rw [size,e]; exact (level_count _).value
  have e (x) : U x ↔ P x ∨ Q x := iff_of_true rfl (em _)
  have d : pow n = k ⊞ size Q n := by
    have t := size_add p q (segL _ _) (fun _ a b => b a) e
    rw [s,show size P n = k from seg_count n k l] at t; exact t
  have add := event_add law.1 p q u (segB n k) (measurable_neg p (segB n k))
    (fun _ a b => b a) e
  have full : event U = C M := M.ext _ _ fun z => (mem_event u z).trans (and_iff_left rfl)
  rw [full,law.1.one] at add
  apply Classical.byContradiction; intro neg
  have t := scale (upNot (law.1.values _ (segB n k)) b0 neg) (pow_pos n)
  have z := scale (local_upper law q (segL n k).neg) (nzPos b0)
  rw [mulC b] at t
  have v := top_bound (upper_add add (mulPos (pow_pos n) (nzPos b0)) t z)
    (Ne.symm (ne_of_lt (mulPos (pow_pos n) (nzPos b0))))
  apply nlt v
  have eq : pow n ⊗ b = k ⊗ b ⊞ size Q n ⊗ b := by rw [←Pmul,←d]
  rw [eq,comm,comm (k ⊗ b)]
  exact strictR _ h

theorem between (v : UnitValue M X) (t : IU851.Below M X a b) :
    ∃ n k, a ⊗ pow n < k ⊗ b ∧ IU851.Below M X k (pow n) := by
  obtain ⟨c,d,u,g⟩ := rise v t
  have b0 := llt (zle _) (below_lt v t)
  let n := b ⊗ d
  let D := pow n
  have nd : n < D := pow_grows _
  let P := fun k => a ⊗ D < k ⊗ b
  obtain ⟨k,h,w⟩ := Machine.least (P:=P)
    ((Num.const _).lt (productD (Num.norm (V.root M)) (Num.const _)))
    ⟨D,by unfold P; rw [mulC D]; exact mulLt (below_lt v t) (pow_pos _)⟩
  have kl : k ⊗ b ≤ a ⊗ D ⊞ b := by
    rcases casesN k with rfl|⟨j,rfl⟩
    · rw [zmul]; exact zle _
    rw [Smul]
    exact monoL b ((total _ _).resolve_right (w j (next _)))
  refine ⟨n,k,h,down v u (pNZ _) ?_⟩
  have q := mulLe kl d
  rw [Pmul,mulSwap k,mulSwap a] at q
  have l := mulLe (Sle.mpr g) D
  rw [Smul,mulSwap c] at l
  exact mulDrop (llt q (tll (strictR _ nd) l))

theorem lower_mono (law : BorelProb M μ) {P Q : Real M → Prop} (p : Region M P)
    (q : Region M Q) (x : BSet P) (y : BSet Q) (s : ∀ r, P r → Q r)
    (h : IU851.Below M (read M μ (event P)) a b) :
    IU851.Below M (read M μ (event Q)) a b := by
  have z : M.sub (event P) (event Q) := by
    intro t; rw [mem_event p,mem_event q]; exact fun u => ⟨u.1,s _ u.2⟩
  exact below_mono (law.values _ x) (law.values _ (IU851.borel_diff y x))
    (IU851.split_add law x y z) h
end IU852FO.Sampler
