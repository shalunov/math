module
public import StrictRootAtlas16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Toric16.Blow
open Newton EAC.ResultI.Toric16.Cauchy
variable {d:ℕ} {J:Type} [Fintype J]

def wall (g:J→Vec d→ℂ) (j:J) (z:Vec (d+1)):=z 0-g j (Fin.tail z)
theorem tail_plot (g:J→Vec d→ℂ) (j:J) (z:Vec (d+1)):Fin.tail (plot g j z)=Fin.tail z:=by funext i;rfl
theorem wall_plot (g:J→Vec d→ℂ) (j k:J) (z:Vec (d+1)):
    wall g k (plot g j z)=z 0+(g j (Fin.tail z)-g k (Fin.tail z)):=by
  rw [wall,tail_plot];change g j (Fin.tail z)+z 0-g k (Fin.tail z)=_;ring
def headRow (d:ℕ):Fin (d+1)→ℕ:=Fin.cons 1 (fun _=>0)
def tailRow (a:Fin d→ℕ):Fin (d+1)→ℕ:=Fin.cons 0 a
theorem head_monom (z:Vec (d+1)):monom (headRow d) z=z 0:=by
  simp [monom,headRow,Fin.prod_univ_succ]
theorem tail_monom (a:Fin d→ℕ) (z:Vec (d+1)):monom (tailRow a) z=monom a (Fin.tail z):=by
  simp [monom,tailRow,Fin.prod_univ_succ,Fin.tail]

theorem named_tail (T:Recipe (d+1)) (p:Vec (d+1)) (a:Fin d→ℕ) (f:Vec d→ℂ)
    (n:NamedAt (Fin.tail (T.map p)) a f):
    NamedAt p (T.order (tailRow a)) (fun t=>f (Fin.tail (T.map t))):=by
  obtain ⟨u,au,nu,e⟩:=n
  let h (t:Vec (d+1)):=Fin.tail (T.map t)
  have ah:AnalyticAt ℂ h p:=analyticAt_pi_iff.mpr fun j=>analyticAt_pi_iff.mp (T.analytic p) j.succ
  refine ⟨u∘h,AnalyticAt.comp (f:=h) au ah,nu,?_⟩
  filter_upwards [ah.continuousAt.tendsto.eventually e] with t eq
  have old:=T.pull (tailRow a) t
  change f (h t)=_;rw [eq,←old,tail_monom];rfl

/-- Lifted nearest-root zones are everywhere resolved, on their entire compact
closures, including parameter points not on the torus. -/
theorem wall_atlas (g:J→Vec d→ℂ) (a:J→J→Fin d→ℕ)
    (gaps:∀j k,j≠k→∀x∈cube d,NamedAt x (a j k) (fun v=>g j v-g k v)):
    ∃L:J→List (Recipe (d+1)),(∀j,Covers (L j)) ∧
      ∀j,∀T∈L j,∀p∈region g j T,∀k,∃e,NamedAt p e (wall g k ∘ patch g j T):=by
  classical
  let pairs (j:J):=(Finset.univ (α:=J)).toList.map fun k=>(headRow d,tailRow (a j k))
  choose L cov order using fun j=>sorted_many (pairs j)
  refine ⟨L,cov,?_⟩
  intro j T ht p hp k
  let v (t:Vec (d+1)):=T.map t 0
  let w (t:Vec (d+1)):=g j (Fin.tail (T.map t))-g k (Fin.tail (T.map t))
  have fv:NamedAt p (T.order (headRow d)) v:=by
    refine ⟨fun _=>1,analyticAt_const,one_ne_zero,Eventually.of_forall fun z=>?_⟩
    change T.map z 0=monom (T.order (headRow d)) z*1;rw [mul_one,←T.pull,head_monom]
  have ident:wall g k ∘ patch g j T=fun t=>v t+w t:=funext fun t=>wall_plot .. 
  by_cases eq:j=k
  · subst k;refine ⟨T.order (headRow d),?_⟩;simpa [ident,w] using fv
  have sub:=T.inside (region_sub _ _ _ hp)
  have fw:NamedAt p (T.order (tailRow (a j k))) w:=named_tail T p _ _ (gaps j k eq _ (fun l=>sub l.succ))
  obtain ⟨e,good⟩:=nearest_unit v w _ _ fv fw (order j T ht _ (List.mem_map.mpr ⟨k,by simp,rfl⟩))
    (selected g j T) hp (fun z h=>⟨h.2.1,by
      have ne:=h.2.2 k;change ‖T.map z 0‖≤‖wall g k (plot g j (T.map z))‖ at ne
      rw [wall_plot] at ne;exact ne⟩)
  exact ⟨e,ident ▸ good⟩

end EAC.ResultI.Toric16.Blow
end
