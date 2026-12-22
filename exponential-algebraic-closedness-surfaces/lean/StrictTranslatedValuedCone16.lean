module
public import StrictOccupiedFurtherInitial16
public import StrictValuedStar16
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP Return14 StrictCone
variable {m n q:ℕ}
theorem inCoeff_positive (c:Vec m) (a:Fin m→ℝ) {s:ℝ} (hs:0<s):
    inCoeff c (fun i=>s*a i)=inCoeff c a:=by
  funext i
  have e:low c (fun i=>s*a i) i↔low c a i:=by simp [low,hs]
  by_cases h:low c a i
  · simp [inCoeff,h,e.mpr h]
  · simp [inCoeff,h,mt e.mp h]

theorem lex_far (c:Vec m) (a b:Fin m→ℝ):∀ᶠ t:ℝ in atTop,
    inCoeff c (fun i=>b i+t*a i)=inCoeff (inCoeff c a) b:=by
  have lim:Tendsto (fun t:ℝ=>t⁻¹) atTop (𝓝[>] 0):=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero,(eventually_gt_atTop (0:ℝ)).mono fun _ h=>inv_pos.mpr h⟩
  filter_upwards [lim.eventually (lex_initial c a b),eventually_gt_atTop (0:ℝ)] with t eq pos
  rw [←eq,←inCoeff_positive c (fun i=>a i+t⁻¹*b i) pos]
  congr 1;funext i;field_simp;ring

theorem inCoeff_common_direction (c:Vec m) (nc:c≠0) (a d:Fin m→ℝ) (incl:∀i,low c a i→low c d i):
    inCoeff c (fun i=>a i+d i)=inCoeff c a:=by
  classical
  obtain ⟨k,win⟩:=winner_exists c nc a
  have wd:=incl _ win
  have both(i):low c (fun i=>a i+d i) i↔low c a i:=by
    refine ⟨fun ⟨nz,le⟩=>?_,fun h=>⟨h.1,fun j hj=>add_le_add (h.2 _ hj) ((incl _ h).2 _ hj)⟩⟩
    have l:=le k win.1
    have dki:=wd.2 i nz
    exact ⟨nz,fun j hj=>by have z:=win.2 j hj;dsimp at l;linarith⟩
  funext i;simp [inCoeff,both]

/-- A fixed bounded translate of the whole weak trivial-score cone lies
in the valued support, *including* directions on its proper boundary.
The further initial at its offset is unchanged throughout the cone. -/
theorem translated_valued_cone (V:HExp q (n+1) m) (c:Vec m) (nc:c≠0)
    (ord:Fin m→ℝ) (v w:Space n) (cone:Set (Space n))
    (weak:∀u∈cone,∀i,low c (costDir V v) i→low c (costDir V u) i)
    (hit:(toricSupport V (inCoeff (inCoeff c (costDir V v)) (fun i=>ord i+costDir V w i))).Nonempty):
    ∀ᶠ t:ℝ in atTop,∀u∈cone,w+t • v+u∈valuedSupport V c ord:=by
  let b(i:Fin m):ℝ:=ord i+costDir V w i
  filter_upwards [lex_far c (costDir V v) b] with t eq u hu
  let a(i:Fin m):ℝ:=b i+t*costDir V v i
  have inc(i)(h:low c a i):low c (costDir V u) i:=by
    have z:inCoeff c a i≠0:=inCoeff_ne.mpr h
    have e:inCoeff c a=inCoeff (inCoeff c (costDir V v)) b:=eq
    rw [e] at z
    exact weak u hu i (inCoeff_ne.mp (inCoeff_ne.mp z).1)
  have C:=inCoeff_common_direction c nc a (costDir V u) inc
  have idn:(fun i=>ord i+costDir V (w+t • v+u) i)=(fun i=>a i+costDir V u i):=by
    funext i
    rw [←one_smul ℝ u,cost_add_smul,cost_add_smul,one_mul,one_smul]
    unfold a b;ring
  change (toricSupport V (inCoeff c _)).Nonempty
  rw [idn,C];exact eq.symm ▸ hit
end EAC.ResultI.Phase15
end

