module
public import StrictLimitIncidence16
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
variable {m:ℕ}
def low (c:Vec m) (a:Fin m→ℝ) (i:Fin m):Prop:=c i≠0 ∧∀j,c j≠0→a i≤a j
def inCoeff (c:Vec m) (a:Fin m→ℝ) (i:Fin m):ℂ:=by classical exact if low c a i then c i else 0
theorem inCoeff_ne {c:Vec m} {a:Fin m→ℝ} {i:Fin m}:inCoeff c a i≠0 ↔ low c a i:=by
  classical
  by_cases hi:low c a i
  · simp [inCoeff,hi,hi.1]
  · simp [inCoeff,hi]
theorem lex_le (a b c d:ℝ):∀ᶠ e:ℝ in 𝓝[>] 0,a+e*b≤c+e*d ↔ a<c ∨ (a=c ∧ b≤d):=by
  rcases lt_trichotomy a c with lt|eq|gt
  · have h:Tendsto (fun e:ℝ=>(c+e*d)-(a+e*b)) (𝓝[>] 0) (𝓝 (c-a)):=by
      have ct:Continuous (fun e:ℝ=>(c+e*d)-(a+e*b)):=by fun_prop
      simpa using (ct.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
    filter_upwards [h.eventually (lt_mem_nhds (sub_pos.mpr lt))] with e he
    exact iff_of_true (sub_pos.mp he).le (Or.inl lt)
  · subst c
    filter_upwards [self_mem_nhdsWithin (a:=0) (s:=Ioi (0:ℝ))] with e he
    simp [mul_le_mul_iff_right₀ (show 0<e from he)]
  · have h:Tendsto (fun e:ℝ=>(a+e*b)-(c+e*d)) (𝓝[>] 0) (𝓝 (a-c)):=by
      have ct:Continuous (fun e:ℝ=>(a+e*b)-(c+e*d)):=by fun_prop
      simpa using (ct.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
    filter_upwards [h.eventually (lt_mem_nhds (sub_pos.mpr gt))] with e he
    exact iff_of_false (not_le_of_gt (sub_pos.mp he)) (by simp [gt.ne',not_lt_of_gt gt])

theorem lex_initial (c:Vec m) (a b:Fin m→ℝ):
    ∀ᶠ e:ℝ in 𝓝[>] 0,inCoeff c (fun i=>a i+e*b i)=inCoeff (inCoeff c a) b:=by
  classical
  have all:∀ᶠ e:ℝ in 𝓝[>] 0,∀i j,a i+e*b i≤a j+e*b j ↔ a i<a j ∨ (a i=a j ∧b i≤b j):=
    eventually_all.mpr fun i=>eventually_all.mpr fun j=>lex_le .. 
  filter_upwards [all] with e hh
  funext i
  have win:low c (fun j=>a j+e*b j) i ↔ low (inCoeff c a) b i:=by
    constructor
    · rintro ⟨live,less⟩
      have first:low c a i:=⟨live,fun j nj=>((hh i j).mp (less j nj)).elim (fun l=>l.le) (fun h=>h.1.le)⟩
      refine ⟨inCoeff_ne.mpr first,fun j nj=>?_⟩
      have best:=inCoeff_ne.mp nj
      exact ((hh i j).mp (less j best.1)).elim (fun l=>False.elim ((best.2 i live).not_gt l)) And.right
    · rintro ⟨win,beats⟩
      have first:=inCoeff_ne.mp win
      refine ⟨first.1,fun j nj=>(hh i j).mpr ?_⟩
      rcases lt_or_eq_of_le (first.2 j nj) with lt|eq
      · exact Or.inl lt
      have fj:low c a j:=⟨nj,fun k nk=>eq ▸ first.2 k nk⟩
      exact Or.inr ⟨eq,beats j (inCoeff_ne.mpr fj)⟩
  by_cases hi:low (inCoeff c a) b i
  · have first:=inCoeff_ne.mp hi.1
    simp [inCoeff,hi,win.mpr hi,first]
  · have bad:=mt win.mp hi
    simp [inCoeff,hi,bad]
end EAC.ResultI.Phase15
end
