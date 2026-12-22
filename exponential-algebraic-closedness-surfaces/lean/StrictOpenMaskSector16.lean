module
public import StrictGuardedChowSeed16
public import StrictGuardedCutPatch16
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.Phase15
open Count.HP Return14
variable {m n q:ℕ}
theorem finite_open_decisions {E J:Type} [TopologicalSpace E] [Finite J] (F:J→Set E) (closed:∀j,IsClosed (F j))
    (A:Set E) (op:IsOpen A) (ne:A.Nonempty):
    ∃O:Set E,IsOpen O∧O.Nonempty∧O⊆A∧∀j,O⊆F j∨O⊆(F j)ᶜ:=by
  classical
  have ind(T:Finset J):∀U:Set E,IsOpen U→U.Nonempty→
      ∃O:Set E,IsOpen O∧O.Nonempty∧O⊆U∧∀j∈T,O⊆F j∨O⊆(F j)ᶜ:=by
    induction T using Finset.induction_on with
    | empty=>exact fun U uo un=>⟨U,uo,un,Subset.rfl,by simp⟩
    | insert j rem _ ih=>
      intro U uo un
      obtain ⟨Q,qo,qn,qu,tests⟩:=ih U uo un
      by_cases yes:Q⊆F j
      · exact ⟨Q,qo,qn,qu,fun i im=>by rcases Finset.mem_insert.mp im with rfl|hi;exact Or.inl yes;exact tests i hi⟩
      obtain ⟨x,xq,xf⟩:=Set.not_subset.mp yes
      refine ⟨Q∩(F j)ᶜ,qo.inter (closed j).isOpen_compl,⟨x,xq,xf⟩,fun _ h=>qu h.1,?_⟩
      intro i im;rcases Finset.mem_insert.mp im with rfl|hi
      · exact Or.inr inter_subset_right
      · exact (tests i hi).imp (Subset.trans inter_subset_left) (Subset.trans inter_subset_left)
  letI:=Fintype.ofFinite J
  obtain ⟨O,o,h,sub,all⟩:=ind Finset.univ A op ne
  exact ⟨O,o,h,sub,fun j=>all j (Finset.mem_univ _)⟩

/-- On a genuine open part of a given full-dimensional directional patch,
all trivial Chow weights have a single minimizer pattern. Its weak cone
contains the leading amplitude r, even if that amplitude is on a wall. -/
theorem open_mask_sector {E:Type} [TopologicalSpace E] (V:HExp q (n+1) m) (c:Vec m)
    (r:Space n) (D:E→Space n) (dc:Continuous D)
    (O:Set E) (op:IsOpen O) (on:O.Nonempty) (δ:ℝ) (dp:0<δ):
    ∃s:ℝ,0<s∧s<δ∧∃Q:Set E,IsOpen Q∧Q.Nonempty∧Q⊆O∧∃u∈Q,
      ∀i,low c (costDir V (r+s • D u)) i→
        low c (costDir V r) i ∧∀x∈Q,low c (costDir V (r+s • D x)) i:=by
  classical
  obtain ⟨a,oa⟩:=on
  have ev:∀ᶠ y in 𝓝 r,∀i,low c (costDir V y) i→low c (costDir V r) i:=by
    simpa using score_winners_near V c (fun _=>0) r
  obtain ⟨N,sub,no,rn⟩:=mem_nhds_iff.mp ev
  have lim:Tendsto (fun t:ℝ=>r+t • D a) (𝓝[>] 0) (𝓝 r):=by
    have cc:Continuous (fun t:ℝ=>r+t • D a):=by fun_prop
    simpa using cc.continuousWithinAt (x:=0) (s:=Ioi (0:ℝ)) |>.tendsto
  have positive:∀ᶠ s:ℝ in 𝓝[>] 0,0<s:=self_mem_nhdsWithin
  obtain ⟨s,small,inside⟩:=(positive.and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds dp)).and (lim.eventually (no.mem_nhds rn)))).exists
  let w(x:E):Space n:=r+s • D x
  have wc:Continuous w:=by unfold w;fun_prop
  let K:Set E:=O ∩ w ⁻¹' N
  have ko:IsOpen K:=op.inter (no.preimage wc)
  let f(i:Fin m)(x:E):ℝ:=costDir V (w x) i
  have fc(i):Continuous (f i):=by
    change Continuous (fun x=>qaxis _ (w x));simp_rw [←qrow_apply];exact (qrow _).continuous.comp wc
  let F(j:Fin m×Fin m):Set E:={x|f j.1 x≤f j.2 x}
  obtain ⟨Q,qo,qn,qk,cases⟩:=finite_open_decisions F (fun j=>isClosed_le (fc _) (fc _)) K ko ⟨a,oa,inside.2⟩
  obtain ⟨u,uq⟩:=qn
  refine ⟨s,small,inside.1,Q,qo,⟨u,uq⟩,fun x hx=>(qk hx).1,u,uq,fun i hit=>⟨sub (qk uq).2 i hit,?_⟩⟩
  intro x xq
  refine ⟨hit.1,fun j jn=>?_⟩
  rcases cases (i,j) with yes|not
  · exact yes xq
  · exact False.elim (not uq (hit.2 j jn))
end EAC.ResultI.Phase15
end

