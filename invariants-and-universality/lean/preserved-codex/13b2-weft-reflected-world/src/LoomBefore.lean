import LoomRegister
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open Fragment

theorem forks (h : Universe V k d H) (P L : V.obj) :
    Enough V H (fun A => V.mem P A → Reading.Tests V P L A) := by
  by_cases u : V.mem P H
  · exact (Reading.tests h u L).apply (fun _ _ a _ => a)
  exact Enough.base (fun _ s p => (u (s _ p)).elim)

/-- One fixed hull supplies the dense-hit test, the explicit common
refinement tests and the master, before its first-coordinate filter. -/
theorem one_setup (M : Presentation (tripleOrder W)) (τ : V.obj)
    (forms : List Formula) (params : List V.obj) (c : Count V S) :
    ∃ k χ H A U F b π d r v X Y Z, Universe V k χ H ∧
      Setup M H A U F S b π τ d r v X Y Z forms ∧
      (∀ x ∈ params, V.mem x A) ∧ Library W H A ∧
      ∀ p, Triple W p → V.mem p A →
        ∃ q, Serves M A b π τ d r v X Y p q ∧ Direct W A q := by
  obtain ⟨T,u⟩ := Cross.digits M V.omega τ
  obtain ⟨f,g,J,l⟩ := schedule V M.carrier M.edges T
  obtain ⟨_,s,w⟩ := Bank13B2.count_union c l.2.2.1
  let list := M.carrier :: M.edges :: τ :: params
  obtain ⟨_,_,_,A,_,_,h,a,z,⟨fl,t,v⟩,i,j⟩ := prepare_over W forms list s
    (fun _ A => Flips W A ∧ (V.mem M.carrier A → Reading.Tests V M.carrier M.edges A) ∧
      ClosedPrefixes V A)
    (fun h p q _ _ => (flips W h p q).both ((forks h M.carrier M.edges).both (prefixes h)))
  have d := a.candidate.slice.d
  obtain ⟨b,b₀,b₁⟩ := d.hull.roster
  obtain ⟨_,_,_,_,y⟩ := reader M u l (fun _ m => i _ ((w _).mpr (.inr m))) b₀ b₁
  obtain ⟨_,_,_,n⟩ := masks y.grid b₀ M.carrier M.edges S
  have p₀ := j M.carrier (by simp [list])
  have setup₀ : Setup M _ _ _ _ S b _ τ _ _ _ _ _ _ forms :=
    ⟨d,p₀,j _ (by simp [list]),j _ (by simp [list]),fun _ m => i _ ((w _).mpr (.inl m)),
      t p₀,v,y,n⟩
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,setup₀,fun x m => j x (by simp [list,m]),z,?_⟩
  intro p valid m
  obtain ⟨x,b,_,q,_,_,rfl⟩ := split_triple W valid
  obtain ⟨_,_,_,_,k,_⟩ := chosen a (d.unpack m).1 q
  obtain ⟨r,t⟩ := direct k fl valid
  exact ⟨_,serve setup₀ (master_direct M t) m r,t⟩

end IU13B2.Dyadic.InternalTree.Loom
