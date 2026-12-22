module
public import WrittenCuts14
public import PfaffCylinders14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open EAC.ResultI.Count.HP.Uniform Uniform.SurfaceCount Uniform.SurfaceSigns Geo
variable {S I X : Type} {n:ℕ}
theorem continuous_cell [TopologicalSpace X] (f : ℝ→X) (T : Finset ℝ)
    (hc : ∀t∉T,ContinuousAt f t) (label:T→Fin 3) : ContinuousOn f (signCell T label) := by
  by_cases hit : ∃t∈signCell T label,t∈T
  · obtain ⟨t,ht,hT⟩:=hit
    have single {u:ℝ} (hu:u∈signCell T label) : u=t := by
      have eq := (hu ⟨t,hT⟩).trans (ht ⟨t,hT⟩).symm
      change sgn3 (u-t)=sgn3 (t-t) at eq
      simp only [sub_self,sgn3,lt_irrefl,ite_false,ite_true] at eq
      split_ifs at eq <;> first | omega | linarith
    exact (show (signCell T label).Subsingleton from fun u hu v hv=>(single hu).trans (single hv).symm).continuousOn f
  exact fun t ht=>(hc t (fun h=>hit ⟨t,ht,h⟩)).continuousWithinAt
theorem regular_image [TopologicalSpace X] (f : ℝ→X) {A:Set ℝ} {T:Finset ℝ} {K:ℕ} (hK:T.card≤K)
    (hc:∀t∉T,ContinuousAt f t) (loc:∀t∉T,∀ᶠ y in 𝓝 t,y∈A ↔ t∈A) : PieceCover (3^K) (f '' A) := by
  classical
  let e := Fintype.equivFin (T→Fin 3)
  let N := Fintype.card (T→Fin 3)
  have hN : N≤3^K := by simp only [N,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe];exact Nat.pow_le_pow_right (by decide) hK
  let D : Fin (3^K)→Set X := fun i=>if h:i.val<N then f '' (A∩signCell T (e.symm ⟨i.val,h⟩)) else ∅
  refine ⟨D,fun i=>?_,?_⟩
  · dsimp only [D];split
    · exact (segment_connected loc _).image _ ((continuous_cell f T hc _).mono inter_subset_right)
    exact isPreconnected_empty
  ext z;constructor
  · rintro ⟨t,ht,rfl⟩
    let tag := fun j:T=>sgn3 (t-j.val)
    refine mem_iUnion.mpr ⟨(e tag).castLE hN,?_⟩
    dsimp only [D,Fin.val_castLE];rw [dite_eq_left (e tag).isLt]
    refine ⟨t,⟨ht,?_⟩,rfl⟩
    change t∈signCell T (e.symm (e tag));rw [e.symm_apply_apply];intro;rfl
  intro ht;obtain ⟨i,hi⟩ := mem_iUnion.mp ht
  dsimp only [D] at hi;split at hi
  · exact image_mono inter_subset_left hi
  exact hi.elim
theorem written_pieces {v : S→ℝ→Space n} (hv : ∀i,(writtenRing S).test (fun z:S×ℝ=>v z.1 z.2 i))
    {P:S×ℝ→Prop} (hp:BoundaryFinite P) : ∃K,∀x,PieceCover K (v x '' {t|P (x,t)}) := by
  classical
  choose k h using fun i=>written_germs (hv i)
  obtain ⟨C,H⟩ := hp
  refine ⟨3^(C+∑i,k i),fun x=>?_⟩
  obtain ⟨T,ht,loc⟩:=H x
  choose A hA reg using fun i=>h i x
  let R := Finset.univ.biUnion A
  have hR : R.card≤∑i,k i := (Finset.card_biUnion_le ..).trans (Finset.sum_le_sum fun i _=>hA i)
  apply regular_image _ (T:=T∪R) ((Finset.card_union_le ..).trans (Nat.add_le_add ht hR))
  · intro t notMem;apply continuousAt_pi.mpr;intro i
    apply (reg i t (fun h=>notMem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)))).1.continuousAt
  exact fun t h=>loc t (fun a=>h (Finset.mem_union_left _ a))
theorem written_pull {f:S×ℝ→ℝ} (hf:(writtenRing S).test f) (p:X→S) :
    (writtenRing X).test (fun z=>f (p z.1,z.2)) := by
  obtain ⟨g,hg,h⟩:=hf
  let σ : Option (S→ℝ)→Option (X→ℝ) := Option.map (· ∘ p)
  refine ⟨fun u=>g (u ∘ σ),hg.pull σ,fun x t=>?_⟩
  change f (p x,t)=g (Program.input x t ∘ σ)
  rw [h];apply congrArg g;funext i;cases i <;> rfl
def curveTrace (v:S→ℝ→Space n) (x:S) := range (v x)
theorem written_spatial {v:S→ℝ→Space n} (hv : ∀i,(writtenRing S).test (fun z:S×ℝ=>v z.1 z.2 i)) (k:ℕ) :
    CutPieces (cylinders (curveTrace v) k) := by
  apply cylinders_closed
  intro I inst F hF
  let P := S × (I→ℝ)
  let w := fun (z:P)=>v z.1
  have hw (i:Fin n) : (writtenRing P).test (fun z:P×ℝ=>w z.1 z.2 i) := written_pull (hv i) Prod.fst
  obtain ⟨K,H⟩:=written_pieces hw (written_path (q:=Prod.snd) hw hF)
  refine ⟨K,fun s q=>?_⟩;convert! H (s,q) using 1
  ext y;constructor
  · rintro ⟨⟨t,rfl⟩,hit⟩;exact ⟨t,hit,rfl⟩
  rintro ⟨t,hit,rfl⟩;exact ⟨⟨t,rfl⟩,hit⟩
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
