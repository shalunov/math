import FirstJump.Minima.Internal.Presentation
import RR.ModelCubeRank
import RR.ModelCover
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
open Classical Computes RR.Internal
set_option maxHeartbeats 3400000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {o a b c d f : Fn M}
variable {x y z r m U V W : Real M} {i j k n t s w : N M}

open RR.Internal.Cubical

/-- Rank at precision n is the numerator of the binary prefix over 2^n. -/
theorem rankPC (u : Computes o a) (v : Computes o b) :
    Computes o (fun i => rank (sample (a i)) (b i)) := by
  have e := ident.right.right.add ident.right.right (o:=o)
  exact loop (s:=fun i => appendBit (sample (a i))) v (kon 0)
    ((samplePC (u.ap ident.left) ident.right.left).ifz e e.succ)

theorem rank_self (m : Real M) : Computes (bit m) (rank m) := by
  have e := ident.right.right.add ident.right.right (o:=bit m)
  exact loop (s:=fun _ => appendBit m) ident (kon 0)
    (((Computes.self (bitIn m)).ap ident.right.left).ifz e e.succ)

theorem rank_mono (x : Real M) (h : i ≤ n) :
    stretch (rank x i) n ≤ stretch (rank x n) i := by
  obtain ⟨k,rfl⟩ := apart h
  have t (j : N M) : stretch (rank x i) j ≤ rank x (plus i j) := by
    apply D.ind (r:=fun j => stretch (rank x i) j ≤ rank x (plus i j)) _ _ _ j
    · let a := Num.norm (IU823FO.V.root M)
      exact (stretchD (Num.const _) a).le (rankD (RV.const x) ((Num.const _).add a))
    · rw [p0,stretch_zero]
      exact refl _
    intro l u
    rw [ps,stretch_s]
    exact ll (sum_mono u u) (rank_interval _ _).1
  rw [stretch_assoc,stretch_swap]
  exact stretch_mono _ (t _)

theorem rank_before (h : i ≤ n) (u : rank x n ≤ rank y n) :
    rank x i ≤ rank y i := by
  obtain ⟨k,rfl⟩ := apart h
  apply (total _ _).resolve_right
  intro e
  have d := rank_grow y e k
  have v := rank_mono x (leP i k)
  rw [stretch_assoc,stretch_swap] at v
  exact nlt (ll (cancel_stretch v) u) d

theorem rank_eq_agree (h : rank x n = rank y n) : Agree x y n :=
  agreeCyl (by rw [rank_inj h]; exact own _ _)

theorem lex_rank (h : LexLE x y) (n : N M) : rank x n ≤ rank y n := by
  apply D.ind (r:=fun i => rank x i ≤ rank y i) _ _ _ n
  · let j := Num.norm (IU823FO.V.root M)
    exact (rankD (RV.const x) j).le (rankD (RV.const y) j)
  · rw [rank_zero,rank_zero]
    exact refl _
  intro i p
  rcases p with t|t
  · have f := h i (rank_eq_agree t)
    rw [rank_next,rank_next,appendBit,appendBit,t]
    rcases bit_cases x i with z|z
    · rw [z,ite_eq_left rfl]
      split
      · exact refl _
      exact .inr (next _)
    rw [z,f z,ite_eq_right nz]
    exact refl _
  exact ll (rank_interval _ _).2 (ll (.inr (evlt t)) (rank_interval _ _).1)

theorem rank_read (g : Computes o (rank m)) : Computes o (bit m) := by
  apply read_tape
  apply (Check.lt (g.add g) (g.ap ident.succ)).congr
  intro i
  change ev (rank m i) < rank m (S i) ↔ _
  rw [rank_next,appendBit]
  rcases bit_cases m i with u|u
  · rw [u,ite_eq_left rfl]
    exact iff_of_false (ir _) (Ne.symm nz)
  rw [u,ite_eq_right nz]
  exact iff_of_true (next _) rfl

/-- A candidate attains the least rank in the finite survivor set. -/
def Best (U : Real M) (n w : N M) :=
  ¬stage U 0 n (sample w) ∧
    ∀ t, t < S (lastWord n) → ¬stage U 0 n (sample t) →
      rank (sample w) n ≤ rank (sample t) n

theorem bestCheck (u : Normal U) (v : TLe U y) :
    Check (bit y) (fun i => Best U (lo i) (hi i)) := by
  apply (u.check v (kon 0) ident.left ident.right).neg.both
  apply checkEvery _ (lastWordPC ident.left).succ
  apply Finite.impliesPC (u.check v (kon 0) ident.left.left ident.right).neg
  exact Check.le (rankPC ident.left.right ident.left.left) (rankPC ident.right ident.left.left)

theorem Best.le (h : Best U n w) (p : ¬stage U 0 n r) :
    rank (sample w) n ≤ rank r n := by
  have d := agreeCyl (sample_mem (Cyl r n))
  have a := h.2 (Cyl r n) (ltS.mpr (level_le _ _ ⟨r,rfl⟩))
    (fun t => p (stageL _ _ _ _ _ (fun _ l => (d _ l).symm) t))
  rwa [← rank_agree d] at a

theorem bestExists (u : ¬OpenAt U 0 m) (n : N M) : ∃ w, Best U n w := by
  let F := fun i => ∃ z, ¬stage U 0 n z ∧ rank z n = i
  have d : D (base M) (fun x => F (asN M x)) := by
    apply D.exR
    let v := RV.view (IU823FO.V.last (base M))
    exact ((stageR U 0 n v).neg).and
      ((rankD v (Num.const _)).eq (Num.norm (IU823FO.V.root M)).up)
  obtain ⟨k,⟨z,t,e⟩,q⟩ := Machine.least (P:=F) d
    ⟨rank m n,m,fun p => u (stage_open _ p),rfl⟩
  have a := agreeCyl (sample_mem (Cyl z n))
  refine ⟨Cyl z n,fun p => t (stageL _ _ _ _ _ (fun _ l => (a _ l).symm) p),?_⟩
  intro w _ p
  rw [← rank_agree a,e]
  exact (total _ _).resolve_right (fun h => q _ h ⟨_,p,rfl⟩)

structure Approx (y m U : Real M) (f : Fn M) : Prop where
  program : Computes (bit y) f
  inside : ¬ OpenAt U 0 m
  least : ∀ z, ¬ OpenAt U 0 z → LexLE m z
  best : ∀ n, Best U n (f n)

theorem RandomMinimum.approx (h : RandomMinimum y m) : ∃ U f, Approx y m U f := by
  obtain ⟨U,t,p,q,l⟩ := h.present
  obtain ⟨f,d,e⟩ := choose_check (P:=Best U) (bestCheck p t) (bestExists q)
  exact ⟨U,f,d,q,l,e⟩

end FirstJump.Minima.Internal
