module
public import CharbonnelPacking14
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Grid
variable {d n N:ℕ} {ι:Type}
/-- Move finitely many vertices by one common arbitrarily small translation. -/
theorem move_vertices {J:Type} [Finite J] {A:Set (Space d)} (ha:IsNowhereDense A)
 (v:J→Space d) {r:ℝ} (pr:0<r):∃t:Space d,dist t 0<r ∧ ∀j,t+v j∉A := by
 let H (j:J):Space d ≃ₜ Space d:=Homeomorph.addRight (v j)
 let W (j:J):Set (Space d):=H j ⁻¹' A
 have thin (j:J):IsNowhereDense (W j):=by
    change interior (closure (H j ⁻¹' A))=∅
    rw [←(H j).preimage_closure,←(H j).preimage_interior,ha,preimage_empty]
 have avoid:= (IsNowhereDense.iUnion thin).isMeagre
 obtain ⟨t,ht,ok⟩:=(dense_of_mem_residual avoid).inter_open_nonempty (ball (0:Space d) r) isOpen_ball ⟨0,mem_ball_self pr⟩
 exact ⟨t,ht,fun j hj=>ok (mem_iUnion.mpr ⟨j,hj⟩)⟩

/-- A lower Vietoris limit containing a ball forces one approximant to hit
every cell of an arbitrarily large separated Cartesian grid whose vertices
all avoid that same approximant. The parameter filter is completely arbitrary. -/
theorem sampling {A:ι→Set (Space (n+1))} {Z:Set (Space (n+1))} {f:Filter ι} [f.NeBot]
 (hits:∀U,IsOpen U→(Z∩U).Nonempty→∀ᶠ j in f,(A j∩U).Nonempty)
 (thin:∀ᶠ j in f,IsNowhereDense (A j)) (op:(interior Z).Nonempty) (N:ℕ) :
 ∃(j:ι) (l u:Fin (n+1)→Fin N→ℝ),
 (∀i, Pairwise (fun p q=>Disjoint (Icc (l i p) (u i p)) (Icc (l i q) (u i q)))) ∧
 (∀c:Cell n N,(A j∩Box (axis l c) (axis u c)).Nonempty) ∧
 (∀(c:Cell n N) x,x∈A j→¬∀i,x i=l i (c i) ∨ x i=u i (c i)) := by
 classical
 obtain ⟨o,ho⟩:=op
 obtain ⟨R,pr,into⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ho)
 let s:=R/(8*((N:ℝ)+1))
 have ps:0<s:=div_pos pr (by positivity)
 have es:8*((N:ℝ)+1)*s=R:=by dsimp [s];field_simp
 let m (i:Fin (n+1)) (k:Fin N):=o i + 4*(k.val:ℝ)*s
 let center (c:Cell n N):Space (n+1):=fun i=>m i (c i)
 have cem (c:Cell n N):center c∈Z:=by
    apply into;apply (dist_pi_lt_iff pr).mpr;intro i
    have bound:(4*((c i).val:ℝ))*s<(8*((N:ℝ)+1))*s:=by
      apply mul_lt_mul_of_pos_right _ ps;have le:(↑(c i).val:ℝ)≤N:=by exact_mod_cast (c i).isLt.le
      linarith
    have zle:0≤4*((c i).val:ℝ)*s:=by positivity
    simpa [center,m,Real.dist_eq,abs_of_nonneg zle,abs_of_pos ps,es] using bound
 have eps:0<s/4:=by positivity
 have each (c:Cell n N):∀ᶠ j in f,(A j∩ball (center c) (s/4)).Nonempty:=
    hits _ isOpen_ball ⟨center c,cem c,mem_ball_self eps⟩
 obtain ⟨j,tj,all⟩:=(thin.and (eventually_all.mpr each)).exists
 let vertex (v:Cell n N × (Fin (n+1)→Bool)):Space (n+1):=fun i=>m i (v.1 i)+(if v.2 i then s else -s)
 obtain ⟨t,st,miss⟩:=move_vertices tj vertex eps
 let l (i:Fin (n+1)) (k:Fin N):=t i+(m i k-s)
 let u (i:Fin (n+1)) (k:Fin N):=t i+(m i k+s)
 refine ⟨j,l,u,?_,?_,?_⟩
 · intro i p q ne
   have sep (a b:Fin N) (lt:a<b):u i a<l i b:=by
      have step:(a.val:ℝ)+1≤b.val:=by exact_mod_cast (show a.val+1≤b.val from lt)
      have mult:=mul_le_mul_of_nonneg_right step ps.le
      dsimp [u,l,m];nlinarith
   rcases lt_or_gt_of_ne ne with lt|gt
   · exact Set.disjoint_left.mpr (fun x hx hy=>((sep _ _ lt).not_ge (hy.1.trans hx.2)).elim)
   exact Set.disjoint_left.mpr (fun x hx hy=>((sep _ _ gt).not_ge (hx.1.trans hy.2)).elim)
 · intro c;obtain ⟨x,hx,near⟩:=all c
   refine ⟨x,hx,fun i=>?_⟩
   have a:|t i|<s/4:=by simpa [Real.dist_eq] using (dist_pi_lt_iff eps).mp st i
   have b:|x i-m i (c i)|<s/4:=by simpa [Real.dist_eq,center] using (dist_pi_lt_iff eps).mp near i
   exact ⟨by dsimp [axis,l];linarith [(abs_lt.mp a).1,(abs_lt.mp a).2,(abs_lt.mp b).1],
     by dsimp [axis,u];linarith [(abs_lt.mp a).1,(abs_lt.mp b).2]⟩
 · intro c x hx he
   let b (i:Fin (n+1)):=decide (x i=u i (c i))
   apply miss (c,b)
   have eq:t+vertex (c,b)=x:=by
     funext i;change t i+(m i (c i)+(if b i then s else -s))=x i
     by_cases hi:x i=u i (c i)
     · simp [b,hi,u]
     have lo: x i=l i (c i):=(he i).resolve_right hi
     simpa [b,hi,l,sub_eq_add_neg] using lo.symm
   rwa [eq]
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Grid
end
