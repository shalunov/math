import TreeStored
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open Fragment FirstTrace IU11121.Forcing IU11121.Extension
variable {forms : List Formula}

open StemCode
variable {π : V.obj}

/-- The choice of the regular stage, its countable hull and its collapse
precedes both the starting condition and the generic. Only the first
coordinate is strengthened. -/
theorem one_step (W : Stock V) (name : EdgeName W N)
    (book : Book V W.Q π b) (dec : Decoder V W.Q π b d)
    (forms : List Formula) (params : List V.obj) (c : Count V S) :
    ∃ k χ H A U f, Universe V k χ H ∧ Ready W H A U f N (missing :: forms) ∧
      V.sub S A ∧ (∀ x ∈ params, V.mem x A) ∧ V.mem π A ∧ V.mem b A ∧ V.mem d A ∧
      ∀ p, V.mem p A → Valid V p →
        ∃ F g R v, OneStep W H A U f N π b d p F g R v (missing :: forms) := by
  obtain ⟨X,x⟩ := V.cartesian W.Q W.Q
  obtain ⟨Y,j,l,hj⟩ := labels V V.omega
  let C₁ := fun A => Flips W A ∧ BitOps V A j ∧ OldCodes W π b A
  let L := X :: N :: π :: b :: d :: j :: params
  obtain ⟨_,_,_,A,_,_,h,k,u,⟨fl,bit,old⟩,s,t⟩ :=
    prepare_over W (missing :: forms) L c (fun _ => C₁)
      (fun h p q o c => (flips W h p q).both
        ((bit_ops h p o j).both (old_codes h q o c book)))
  have inside (i) (r : i ∈ params) : V.mem i A := t _ (by simp [L,r])
  have a := t π (by simp [L])
  have b₀ := t b (by simp [L])
  have d₀ := t d (by simp [L])
  have data : BitData V A j := ⟨t j (by simp [L]),⟨Y,l,hj⟩,bit⟩
  have r : Ready W _ A _ _ N (missing :: forms) :=
    ⟨k,u,List.mem_cons_self ..,name,t N (by simp [L]),_,t X (by simp [L]),x⟩
  refine ⟨_,_,_,_,_,_,h,r,s,inside,a,b₀,d₀,?_⟩
  intro p m v
  obtain ⟨_,_,_,_,w⟩ := r.run m v
  have atm : Atomic W _ _ _ _ _ _ _ _ := ⟨w.hull,u.atom⟩
  exact ⟨_,_,_,_,w,unchanged atm u.ground r.app w.read.eval data,
    fun _ n e => store r old book dec a b₀ d₀ (w.names _ n e),fun _ y => direct w.hull fl y⟩

theorem supplied (W : Stock V) (forms : List Formula) (params : List V.obj) (c : Count V S) :
    ∃ N π b d k χ H A U f, EdgeName W N ∧ Book V W.Q π b ∧ Decoder V W.Q π b d ∧
      Universe V k χ H ∧ Ready W H A U f N (missing :: forms) ∧
      V.sub S A ∧ (∀ x ∈ params, V.mem x A) ∧ V.mem π A ∧ V.mem b A ∧ V.mem d A ∧
      ∀ p, V.mem p A → Valid V p →
        ∃ F g R v, OneStep W H A U f N π b d p F g R v (missing :: forms) := by
  obtain ⟨_,n⟩ := edge_name W
  obtain ⟨π,j,b⟩ := book_exists W
  obtain ⟨_,d⟩ := decoder_exists V W.Q π j
  obtain ⟨_,_,_,_,_,_,w⟩ := one_step W n b d forms params c
  exact ⟨_,_,_,_,_,_,_,_,_,_,n,b,d,w⟩

end IU13B2.Dyadic.InternalTree
