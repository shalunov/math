module
public import StrictMovingLogOrder16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
open Return14 StrictCone.Freeze15
variable {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R]
variable {m n q d:ℕ}

/-- On one principal open all toric nonemptiness decisions for a prescribed
finite family of Chow masks are constant, with a simultaneous algebraic bank
of nonzero coordinate-root polynomials for every nonempty mask. -/
theorem generic_face_patterns {J:Type} [Fintype J] (V:HExp q (n+1) m) (c:J→Fin m→R):
    ∃h:R,h≠0∧∃G:Set J,∃P:J→Fin n→Polynomial R,(∀s i,P s i≠0)∧
    ∀τ:R→ₐ[ℂ]ℂ,τ h≠0→∀s,
      ((toricSupport V (fun i=>τ (c s i))).Nonempty ↔ s∈G) ∧
      (s∈G→∃y:Vec n,(0,y)∈toricSupport V (fun i=>τ (c s i))∧∀i,(P s i).eval₂ τ.toRingHom (y i)=0):=by
  classical
  let G:Set J:={s|∀r:R,r≠0→∃τ:R→ₐ[ℂ]ℂ,τ r≠0∧(toricSupport V (fun i=>τ (c s i))).Nonempty}
  have one (s:J):∃(P:Fin n→Polynomial R)(h:R),(∀i,P i≠0)∧h≠0∧
      ∀τ:R→ₐ[ℂ]ℂ,τ h≠0→
      ((toricSupport V (fun i=>τ (c s i))).Nonempty ↔ s∈G)∧
      (s∈G→∃y:Vec n,(0,y)∈toricSupport V (fun i=>τ (c s i))∧∀i,(P i).eval₂ τ.toRingHom (y i)=0):=by
    by_cases yes:s∈G
    · obtain ⟨P,good,h,hn,sel⟩:=chow_face_multisection V (c s) yes
      exact ⟨P,h,good,hn,fun τ ok=>⟨⟨fun _=>yes,fun _=>by obtain ⟨y,hy,_⟩:=sel τ ok;exact ⟨_,hy⟩⟩,fun _=>sel τ ok⟩⟩
    · have no:=yes
      change ¬∀r:R,r≠0→∃τ:R→ₐ[ℂ]ℂ,τ r≠0∧(toricSupport V (fun i=>τ (c s i))).Nonempty at no
      push Not at no
      obtain ⟨h,hn,empty⟩:=no
      refine ⟨fun _=>1,h,fun _=>one_ne_zero,hn,fun τ ok=>⟨⟨fun has=>?_,fun hit=>False.elim (yes hit)⟩,fun hit=>False.elim (yes hit)⟩⟩
      exact False.elim (has.ne_empty (empty τ ok))
  choose P h good hn sel using one
  refine ⟨∏s,h s,Finset.prod_ne_zero_iff.mpr (fun s _=>hn s),G,P,good,fun τ ok s=>sel s τ ?_⟩
  rw [map_prod] at ok
  exact Finset.prod_ne_zero_iff.mp ok _ (Finset.mem_univ s)

/-- Coordinate-polynomial multisection plus actual orders at a moving point
gives a rational valuation and a simultaneous nonzero residue of actual
points, not phantom roots in a postulated valued field. -/
theorem actual_face_weight (V:HExp q (n+1) m) (c:Fin m→R) (P:Fin n→Polynomial R)
    (hp:∀i,P i≠0) (h:R)
    (sel:∀τ:R→ₐ[ℂ]ℂ,τ h≠0→∃y:Vec n,(0,y)∈toricSupport V (fun i=>τ (c i))∧∀i,(P i).eval₂ τ.toRingHom (y i)=0)
    (τ:Vec (d+1)→R→ₐ[ℂ]ℂ) (x:Vec (d+1))
    (a:∀i,↥(P i).support→ℤ) (u:∀i,↥(P i).support→Vec (d+1)→ℂ)
    (unit:∀i (j:↥(P i).support),OrderUnit (fun z=>τ z ((P i).coeff j.val)) x (a i j) (u i j))
    (p:ℕ→Vec (d+1)) (t:ℕ→ℝ) (lim:Tendsto p atTop (𝓝 x)) (clk:∀ᶠ j in atTop,p j 0=(Real.exp (-t j):ℂ))
    (live:∀ᶠ j in atTop,τ (p j) h≠0):
    ∃w:Fin n→ℚ,∃φ:ℕ→ℕ,Tendsto φ atTop atTop∧∃Y:ℕ→Vec n,
    (∀j,(0,Y j)∈toricSupport V (fun i=>τ (p (φ j)) (c i)))∧∃v:Vec n,Torus v∧
    Tendsto (fun j i=>(Real.exp (-t (φ j)*(w i:ℝ)):ℂ)*Y j i) atTop (𝓝 v):=by
  classical
  let I(i:Fin n):=↥(P i).support
  let (i:Fin n):Nonempty (I i):=(Polynomial.support_nonempty.mpr (hp i)).to_subtype
  choose C cp good using fun (i:Fin n) (j:I i)=>order_log_bound (unit i j) p t lim clk
  let B:=∑i,∑j:I i,C i j
  have bp:0≤B:=Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>cp i j))
  have bd(i)(j:I i):C i j≤B:=(Finset.single_le_sum (fun k _=>cp i k) (Finset.mem_univ j)).trans (Finset.single_le_sum (f:=fun l=>∑k:I l,C l k) (fun l _=>Finset.sum_nonneg (fun k _=>cp l k)) (Finset.mem_univ i))
  have ev:=live.and (eventually_all.mpr fun i=>eventually_all.mpr (good i))
  obtain ⟨N,usable⟩:=eventually_atTop.mp ev
  let shift(j:ℕ):=j+N
  have safe(j):=usable (shift j) (Nat.le_add_left N j)
  have ts:Tendsto shift atTop atTop:=tendsto_atTop_mono (fun j=>Nat.le_add_right j N) tendsto_id
  choose Y member roots using fun j=>sel (τ (p (shift j))) (safe j).1
  let g(j:ℕ)(i:Fin n)(l:I i):ℂ:=τ (p (shift j)) ((P i).coeff l.val)
  have sum(j i):∑l:I i,g j i l*Y j i ^ l.val=0:=by
    rw [Finset.sum_coe_sort (P i).support (fun l=>τ (p (shift j)) ((P i).coeff l)*Y j i^l)]
    change (∑l∈(P i).support,(τ (p (shift j))).toRingHom ((P i).coeff l)*Y j i^l)=0
    simpa only [Polynomial.eval₂_eq_sum,Polynomial.sum] using roots j i
  obtain ⟨w,φ,top,v,tor,res⟩:=multiroot_weight (fun i (l:I i)=>l.val) (fun _=>Subtype.val_injective)
    (fun i l=> -a i l) g (fun j i l=>( (safe j).2 i l).1) Y (fun j=>(member j).2.1) (t∘shift) B bp
    (fun j i l=>(( (safe j).2 i l).2).trans (bd i l)) sum
  exact ⟨w,shift∘φ,ts.comp top,Y∘φ,fun j=>member (φ j),v,tor,res⟩
end EAC.ResultI.Phase15
end

