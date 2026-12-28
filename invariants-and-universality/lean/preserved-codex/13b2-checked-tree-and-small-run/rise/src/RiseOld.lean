import RiseEcho
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

variable {M : ZFCModel.{0}} (e : Inclusion V M)

theorem adjoined (a x : V.obj) :
    e.j (V.adjoin a x) = M.adjoin (e.j a) (e.j x) := by
  apply M.laws.ext
  intro t
  rw [e.members,M.adjoin_iff,e.members]
  constructor
  · rintro ⟨y,h,rfl⟩
    exact ((V.adjoin_iff _ _ _).mp h).imp (fun b => ⟨_,b,rfl⟩) (congrArg e.j)
  rintro (⟨y,h,rfl⟩|rfl)
  · exact ⟨_,(V.adjoin_iff _ _ _).mpr (.inl h),rfl⟩
  exact ⟨_,(V.adjoin_iff _ _ _).mpr (.inr rfl),rfl⟩

theorem old_family {u : M.obj} (h : Family V X K) (s : M.sub u (e.j X)) (r : FiniteSet M u) :
    M.mem u (e.j K) := by
  apply closed_finite _ _ s r
  · rw [←lift_empty e]
    exact (e.mem _ _).mpr ((h _).mpr ⟨fun _ t => (V.laws.empty_spec _ t).elim,empty_finite V⟩)
  intro b x i j
  obtain ⟨B,k,rfl⟩ := (e.members _ _).mp i
  obtain ⟨y,m,rfl⟩ := (e.members _ _).mp j
  rw [←adjoined]
  obtain ⟨d,f⟩ := (h _).mp k
  exact (e.mem _ _).mpr ((h _).mpr
    ⟨fun z a => ((V.adjoin_iff _ _ _).mp a).elim (d _) (fun v => v.symm ▸ m),finite_add f⟩)

theorem old_word {u : M.obj} (m : V.mem k V.omega) (d : M.sub u (e.j k)) :
    ∃ v, V.sub v k ∧ e.j v = u := by
  obtain ⟨X,h⟩ := family_exists V k
  have a := (e.mem _ _).mpr m
  rw [e.natural] at a
  obtain ⟨v,t,b⟩ := (e.members _ _).mp (old_family e h d (finite_of_le (sub_bound d) a))
  exact ⟨_,((h _).mp t).1,b⟩

theorem old_tag {u : M.obj} (d : Bank V B) (h : Rounded M M.omega u) :
    M.mem u (e.j B) := by
  obtain ⟨i,k,x,y,rfl,a,b,c,f⟩ := h
  obtain ⟨_,j,rfl⟩ := (Reading.digit e _).mp a
  obtain ⟨_,l,rfl⟩ := (Reading.digit e _).mp b
  obtain ⟨_,m,rfl⟩ := old_word e l c
  obtain ⟨_,n,rfl⟩ := old_word e j f
  unfold tag
  simp only [←e.ordered]
  exact (e.mem _ _).mpr ((d _).mpr ⟨_,_,_,_,rfl,j,l,m,n⟩)

theorem old_stem {W : Stock M} {s u : M.obj} (d : Bank V B) (h : Family V B K)
    (t : PairOK W s u) : ∃ z, V.mem z K ∧ e.j z = s := by
  obtain ⟨T,w⟩ := valid_stems_exist W
  obtain ⟨Y,y,_,_⟩ := rounded_bank W
  obtain ⟨j,l⟩ := valid_sub w y ((w _).mpr ⟨t.1,t.2.2⟩)
  exact (e.members _ _).mp (old_family e h (fun _ i => old_tag e d ((y _).mp (j _ i))) l)

end IU13B2.Dyadic.InternalTree.Rise
