module
public import StrictFeasibleLevel15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP Tropical
variable {d n a:ℕ} {J:Type}
def rightL (d n:ℕ):Space (d+n)→L[ℝ]Space n:=ContinuousLinearMap.pi fun i=>ContinuousLinearMap.proj (R:=ℝ) (Fin.natAdd d i)
def leftL (d n:ℕ):Space (d+n)→L[ℝ]Space d:=ContinuousLinearMap.pi fun i=>ContinuousLinearMap.proj (R:=ℝ) (Fin.castAdd n i)
def extendL (d n:ℕ):Space n→L[ℝ]Space (d+n):=
  ContinuousLinearMap.pi (Fin.append 0 (fun i=>ContinuousLinearMap.proj (R:=ℝ) i))
@[simp] theorem right_extend (u:Space n):rightL d n (extendL d n u)=u:=by
  funext i;change Fin.append (0:Fin d→_) (fun i=>ContinuousLinearMap.proj (R:=ℝ) i) (Fin.natAdd d i) u=u i
  rw [Fin.append_right];rfl
theorem append_rightV (u:Space d) (v:Space n):rightL d n (Fin.append u v)=v:=by
  funext i;exact Fin.append_right ..
theorem append_leftV (u:Space d) (v:Space n):leftL d n (Fin.append u v)=u:=by
  funext i;exact Fin.append_left ..

def freeCell (d:ℕ) (P:Tropical.Cell (Space n)):Tropical.Cell (Space (d+n)) where
  o:=extendL d n P.o
  S:=P.S.comap (rightL d n).toLinearMap
  m:=P.m
  a:=fun j=>(P.a j).comp (rightL d n)
  b:=P.b
  pos:=P.pos
  facet j:=by
    obtain ⟨v,vS,act,strict⟩:=P.facet j
    exact ⟨extendL d n v,by change rightL d n _∈P.S;simpa using vS,by simpa using act,fun i ne=>by simpa using strict i ne⟩

theorem free_carrier (P:Tropical.Cell (Space n)) (x:Space (d+n)):
    x∈(freeCell d P).carrier ↔ rightL d n x∈P.carrier:=by
  change (rightL d n (x-extendL d n P.o)∈P.S ∧_) ↔ _
  simp only [Cell.carrier,freeCell,map_sub,right_extend,ContinuousLinearMap.comp_apply,Set.mem_ofPred_eq]
theorem free_active (P:Tropical.Cell (Space n)) (x:Space (d+n)) (j:Fin P.m):
    (freeCell d P).active x j ↔ P.active (rightL d n x) j:=by
  simp only [Cell.active,freeCell,ContinuousLinearMap.comp_apply,map_sub,right_extend]
theorem free_wall (P:Tropical.Cell (Space n)) (x:Space (d+n)) (j:Fin P.m):
    (freeCell d P).Wall x j ↔ P.Wall (rightL d n x) j:=by
  constructor
  · rintro ⟨ha,hb,hc⟩;exact ⟨(free_carrier ..).1 ha,(free_active ..).1 hb,fun i=>fun hi=>hc i ((free_active ..).2 hi)⟩
  · rintro ⟨ha,hb,hc⟩;exact ⟨(free_carrier ..).2 ha,(free_active ..).2 hb,fun i=>fun hi=>hc i ((free_active ..).1 hi)⟩
theorem free_tangent (P:Tropical.Cell (Space n)) (j:Fin P.m):
    (freeCell d P).tangent j=(rightL d n) ⁻¹' P.tangent j:=rfl
theorem free_balanced (P:J→Tropical.Cell (Space n)) (hb:Tropical.Balanced P):
    Tropical.Balanced (fun j=>freeCell d (P j)):=by
  intro i x k wall
  obtain ⟨m,f,u,tot,havei,neighbors⟩:=hb i _ k ((free_wall ..).1 wall)
  refine ⟨m,f,fun j=>extendL d n (u j),by rw [←map_sum,tot,map_zero],havei,?_⟩
  intro j;obtain ⟨l,w,e,mem,sign⟩:=neighbors j
  exact ⟨l,(free_wall ..).2 w,congrArg (fun s=>(rightL d n) ⁻¹' s) e,by change rightL d n (extendL d n (u j))∈(P (f j)).S;simpa using mem,by change (P (f j)).a l (rightL d n (extendL d n (u j)))<0;simpa using sign⟩
end EAC.ResultI.Phase15
end
