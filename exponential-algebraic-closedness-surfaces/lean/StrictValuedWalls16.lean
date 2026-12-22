module
public import StrictEveryInitial16
public import TropicalUnion15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14
variable {n m q:ℕ}
theorem winner_exists (c:Vec m) (nz:c≠0) (a:Fin m→ℝ):∃i,low c a i:=by
  classical
  let B:Finset (Fin m):=Finset.univ.filter (fun i=>c i≠0)
  have ne:B.Nonempty:=by
    by_contra emp;apply nz;ext i;by_contra non;exact emp ⟨i,by simpa [B] using non⟩
  obtain ⟨j,mem,less⟩:=B.exists_min_image a ne
  exact ⟨j,(Finset.mem_filter.mp mem).2,fun i hi=>less i (by simp [B,hi])⟩
/-- An initial corresponding to a larger minimizer set specializes along
the exact chord to the smaller one. No genericity or regular subdivision
assumption on the coefficient heights. -/
theorem chord_initial (c:Vec m) (nc:c≠0) (a b:Fin m→ℝ)
    (incl:∀i,low c b i→low c a i):
    inCoeff (inCoeff c a) (fun i=>b i-a i)=inCoeff c b:=by
  classical
  obtain ⟨z,hz⟩:=winner_exists c nc b
  have za:=incl z hz
  have win (i): low (inCoeff c a) (fun j=>b j-a j) i ↔ low c b i:=by
    constructor
    · rintro ⟨nn,le⟩;have ai:=inCoeff_ne.mp nn
      have e:a i=a z:=le_antisymm (ai.2 _ za.1) (za.2 _ ai.1)
      have bz:=le z (inCoeff_ne.mpr za)
      refine ⟨ai.1,fun j hj=>?_⟩
      have bj:=hz.2 j hj;dsimp at bz;linarith
    · intro bi;have ai:=incl i bi
      refine ⟨inCoeff_ne.mpr ai,fun j hj=>?_⟩
      have aj:=inCoeff_ne.mp hj
      have e:a i=a j:=le_antisymm (ai.2 _ aj.1) (aj.2 _ ai.1)
      have l:=bi.2 _ aj.1;dsimp;linarith
  funext i
  by_cases lo:low c b i
  · simp [inCoeff,lo,incl i lo,(win i).mpr lo]
  · simp [inCoeff,lo,mt (win i).mp lo]

theorem score_difference (V:HExp q (n+1) m) (a:Fin m→ℝ) (w v:Space n):
    costDir V (v-w)=(fun i=>(a i+costDir V v i)-(a i+costDir V w i)):=by
  funext i;simp only [costDir,←qrow_apply,map_sub];ring
/-- The true valued support is closed under passage to weak faces of the
coherent score regions; a torus point cannot simply escape into an
ambient projective coordinate stratum on a specialization. -/
theorem valued_face_closed (V:HExp q (n+1) m) (inj:Function.Injective V) (c:Vec m) (a:Fin m→ℝ)
    (nc:c≠0) (w v:Space n) (hit:v∈valuedSupport V c a)
    (incl:∀i,low c (fun j=>a j+costDir V v j) i→low c (fun j=>a j+costDir V w j) i)
    (good:let h:=inCoeff c (fun j=>a j+costDir V w j); h≠0∧incidenceComplete V h):
    w∈valuedSupport V c a:=by
  let h:=inCoeff c (fun j=>a j+costDir V w j)
  have reduced:inCoeff h (costDir V (v-w))=inCoeff c (fun j=>a j+costDir V v j):=by
    rw [score_difference V a];exact chord_initial c nc _ _ incl
  have ray:v-w∈Trop (toricSupport V h):=face_tropical V inj good.1 good.2 (v-w) (reduced ▸ hit)
  change (toricSupport V h).Nonempty;by_contra empty
  rw [not_nonempty_iff_eq_empty.mp empty,trop_empty] at ray;exact ray
end EAC.ResultI.Phase15
end
