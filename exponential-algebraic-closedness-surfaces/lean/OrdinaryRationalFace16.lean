module
public import OrdinaryAffinePoly16
public import OrdinaryVisibleStable16
public import StrictTranslatedInitial15
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
open scoped Classical
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Tropical
variable {n a q m k d:ℕ}
theorem weak_rational_cell (V:HExp q (n+1) m)(c:Vec m)(a:Fin m→ℚ)(I:Finset (Fin m))
    (non:(weakScoreCell V c a I).Nonempty):
    ∃P:Cell (Space n),P.carrier=weakScoreCell V c a I ∧ rationalCell P:=by
  classical
  let J:=↥I × {j:Fin m//c j≠0}
  let h:=fun j:J=>rowScore V j.1.val-rowScore V j.2.val
  let b:=fun j:J=>a j.2.val-a j.1.val
  have eq(x:Space n):x∈weakScoreCell V c a I ↔ ∀j:J,qrow (h j) x≤(b j:ℝ):=
    ⟨fun z j=>by simpa only [qrow_apply] using z _ j.1.property _ j.2.property,
     fun z i hi l hl=>by simpa only [qrow_apply] using z (⟨i,hi⟩,⟨l,hl⟩)⟩
  obtain ⟨o,ho⟩:=non
  obtain ⟨P,rep⟩:=polyhedron_cell (fun j:J=>qrow (h j)) (fun j=>(b j:ℝ)) ⟨o,(eq o).mp ho⟩
  have ce:P.carrier=weakScoreCell V c a I:=rep.trans (Set.ext fun x=>(eq x).symm)
  let e:Fin (Fintype.card J)≃J:=(Fintype.equivFin J).symm
  refine ⟨P,ce,_,h∘e,b∘e,fun x=>?_⟩
  rw [ce,eq];simp only [qrow_apply,Function.comp_apply]
  exact ⟨fun v j=>v _,fun v j=>by simpa using v (e.symm j)⟩
theorem projected_inward_patch (P:Cell (Space n))(N:Space n→L[ℝ]Space d)(op:(interior (N '' P.carrier)).Nonempty)
    {w:Space n}(hw:w∈P.carrier):∃U:Set (Space d),IsOpen U ∧ U.Nonempty ∧
    U⊆N '' {u|u∈P.S ∧ ∀j,P.active w j→P.a j u≤0}:=by
  let U:=(fun v:Space d=>v+N w) ⁻¹' interior (N '' P.carrier)
  obtain ⟨u,hu⟩:=op
  refine ⟨U,isOpen_interior.preimage (continuous_id.add continuous_const),⟨u-N w,by simpa [U]⟩,?_⟩
  intro y hy
  obtain ⟨x,hx,e⟩:=interior_subset (show y+N w∈interior (N '' P.carrier) from hy)
  refine ⟨x-w,⟨?_,fun j act=>?_⟩,by rw [map_sub,e,add_sub_cancel_right]⟩
  · simpa only [sub_sub_sub_cancel_right] using P.S.sub_mem hx.1 hw.1
  · change P.a j (w-P.o)=P.b j at act
    have h:=hx.2 j;rw [map_sub] at h act ⊢;linarith
theorem stable_score_face (V:HExp q (n+1) m)(c:Vec m)(a:Fin m→ℚ)(K:Finset (Finset (Fin m)))
    {Γ:Set (Space n)}(rep:Γ=⋃I∈K,weakScoreCell V c a I)(N:Space n→L[ℝ]Space d)
    (f:ℝ→Space n)(hf:unaryCurve f)(vis:∀ᶠt:ℝ in atTop,(Real.log t)⁻¹ • f t∈visibleLocus Γ N):
    ∃P:Cell (Space n),rationalCell P ∧ P.carrier⊆Γ ∧ (interior (N '' P.carrier)).Nonempty ∧
      ∀ᶠt:ℝ in atTop,(Real.log t)⁻¹ • f t∈P.carrier:=by
  classical
  let S:=fun i:↥K=>weakScoreCell V c a i.val
  have eq:Γ=⋃ i:↥K,S i:=by rw [rep];ext; simp [S]
  have df(i:↥K):Local.Def (S i):=by
    obtain ⟨E,ee⟩:=encode_weak_cells V c a {i.val}
    simpa only [Finset.mem_singleton,iUnion_iUnion_eq_left] using E.encoded_def ee
  obtain ⟨i,op,here⟩:=stable_piece S (fun _=>weak_closed ..) df N f hf (eq ▸ vis)
  obtain ⟨t,ht⟩:=here.exists
  obtain ⟨P,ce,rat⟩:=weak_rational_cell V c a i.val ⟨_,ht⟩
  exact ⟨P,rat,by rw [ce,eq];exact subset_iUnion S i,by rw [ce];exact op,by rw [ce];exact here⟩
end EAC.ResultI.Phase15
end
